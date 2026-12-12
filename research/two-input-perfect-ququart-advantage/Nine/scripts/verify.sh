#!/usr/bin/env bash
set -euo pipefail
if [[ $# -ne 1 || "$1" != "--local-only" || "$(uname -s)" != Linux ]]; then
  echo 'Run on Linux with --local-only and the matching Mathlib environment.' >&2
  exit 2
fi
cd "$(dirname "$0")"
script=verify.sh
if [[ ! -f Identities.lean ]]; then cd ..; script=scripts/verify.sh; fi
tmp="$(mktemp -d "$PWD/.check.XXXXXXXX")"
trap 'rm -rf -- "$tmp"' EXIT
export TMPDIR="$tmp"
export LEAN_PATH="$tmp:$LEAN_PATH"
if ! command -v rustc >/dev/null; then export PATH="$HOME/.cargo/bin:$PATH"; fi
rustc --version
lean --version | grep -F 'version 4.33.1,'
files=(Bridge Local Identities Cycles Signed OldData Support Relabel Eight Catalogue ExtraData ImpossibleData Extension Verify9 Descent Game Final)
sha256sum "${files[@]/%/.lean}" certificate.tsv make8.rs make9.rs "$script"
cp -- "${files[@]/%/.lean}" certificate.tsv make8.rs make9.rs "$tmp/"
if [[ -f Checked9.lean ]]; then cp -- Checked9.lean "$tmp/original"; fi
cd "$tmp"
for producer in make8 make9; do
  rustc --edition=2021 -D warnings -O -C overflow-checks=yes -C codegen-units=1 "$producer.rs" -o "./$producer"
done
./make8 > rebuilt
cmp rebuilt Eight.lean
./make9 certificate.tsv
if [[ -f original ]]; then cmp original Checked9.lean; fi
echo '443a8ae9903007a7bc0129f33ad8a3cd195f37fb49e586bdadac9fc0c47e3118  Checked9.lean' | sha256sum -c -
sha256sum Checked9.lean
echo 'PASS exact reconstruction of both decision trees'
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' *.lean; then exit 1; fi
check_lean() {
  local file="$1" expected="$2" log="$tmp/$1.log"
  local args=()
  if [[ "$file" == Checked9 ]]; then args+=(-DElab.async=false); fi
  lean -j2 "${args[@]}" -o "$tmp/$file.olean" "$file.lean" 2>&1 | tee "$log"
  if grep -Eq 'warning:|error:|sorryAx' "$log"; then exit 1; fi
  test "$(grep -Ec "^'Ququart\\..*' depends on axioms: \\[propext(, Classical.choice)?(, Quot.sound)?\\]$" "$log")" = "$expected"
}
check_lean Bridge 10
check_lean Local 10
check_lean Identities 5
check_lean Cycles 3
check_lean Signed 3
check_lean OldData 1
check_lean Support 1
check_lean Relabel 1
check_lean Eight 3
check_lean Catalogue 3
check_lean ExtraData 1
check_lean ImpossibleData 1
check_lean Extension 2
check_lean Verify9 2
check_lean Descent 2
check_lean Game 4
check_lean Checked9 1
check_lean Final 6
for theorem in all_pairs simulation no_advantage universal_pairing simulate_fin2 uniform_decoder; do
  grep -Fxq "'Ququart.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/Final.log"
done
echo 'PASS Ququart.no_advantage and Ququart.universal_pairing from regenerated proof terms'
