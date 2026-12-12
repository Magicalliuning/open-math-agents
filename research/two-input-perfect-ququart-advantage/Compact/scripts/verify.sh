#!/usr/bin/env bash
set -euo pipefail
if [[ $# -ne 1 || "$1" != "--local-only" || "$(uname -s)" != Linux ]]; then
  echo 'Run on Linux with --local-only in the matching Mathlib environment.' >&2
  exit 2
fi
cd "$(dirname "$0")"
if [[ ! -f Ququart.lean ]]; then cd ..; fi
tmp="$(mktemp -d "$PWD/.check.XXXXXXXX")"
trap 'rm -rf -- "$tmp"' EXIT
export TMPDIR="$tmp"
lean --version | grep -F 'version 4.33.1,'
size=$(wc -c < Ququart.lean)
test "$size" -le 500000
echo "Lean source bytes $size"
sha256sum Ququart.lean
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|#eval)([^[:alnum:]_]|$)' Ququart.lean; then exit 1; fi
base=../Nine
if [[ ! -d "$base" ]]; then base=../nine; fi
if [[ -f pack.rs && -f Unpack.lean && -f "$base/certificate.tsv" ]]; then
  if ! command -v rustc >/dev/null; then export PATH="$HOME/.cargo/bin:$PATH"; fi
  rustc --version
  sha256sum pack.rs Unpack.lean
  cp "$base"/*.lean "$base/certificate.tsv" pack.rs Unpack.lean "$tmp/"
  (cd "$tmp" && rustc --edition=2021 -C overflow-checks=yes -C codegen-units=1 -Dwarnings pack.rs -o pack && ./pack certificate.tsv)
  cmp "$tmp/Ququart.lean" Ququart.lean
  echo 'PASS byte-identical packing from the modular sources'
fi
cp Ququart.lean "$tmp/Ququart.lean"
cd "$tmp"
nice -n 19 lean -j2 -DElab.async=false -DwarningAsError=true -o Ququart.olean Ququart.lean 2>&1 | tee result
if grep -Eq 'warning:|error:|sorryAx' result; then exit 1; fi
for theorem in Coverage.all9checked no_advantage universal_pairing uniform_decoder; do
  grep -Fxq "'Ququart.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" result
done
echo 'PASS self-contained single-file kernel proof under 500000 bytes'
