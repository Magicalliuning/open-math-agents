/- Pure proof-data expansion at elaboration time. The only possible tree
expressions have four constructors and literal natural numbers. The kernel
still has to check the predicates on these trees, and on every table. -/
namespace Ququart.Packing
open Lean Elab Term
open Ququart.Coverage
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def digit64 (c : Char) : Nat :=
  let u := c.toNat
  if 65 ≤ u && u ≤ 90 then u-65 else if 97 ≤ u && u ≤ 122 then u-71
  else if 48 ≤ u && u ≤ 57 then u+4 else if u == 45 then 62 else 63

abbrev Input := Array Nat × Nat
abbrev Decoder := StateM Input

def one : Decoder Nat := fun (a,i) => (a[i]!,a,i+1)
def fixed (n : Nat) : Decoder Nat := do
  let mut v := 0
  for i in [:n] do v := v ||| ((← one) <<< (i*6))
  return v

def variableNat : Decoder Nat := do
  let mut v := 0
  for i in [:10] do
    let d ← one
    v := v ||| ((d%32) <<< (5*i))
    if d < 32 then break
  return v

def decode {α} (p : Decoder α) (s : String) : α :=
  (p (s.toList.toArray.map digit64,0)).1

def indices (k n : Nat) := (List.range n).filter fun i => k.testBit i
def four : Array Nat := ((List.range 512).filter fun k => (indices k 9).length == 4).toArray
def sparse (m : Nat) : Nat := Id.run do
  let mut v := 0
  for i in [:four.size] do
    if m.testBit i then v := v ||| (1 <<< four[i]!)
  return v

def tuple (n k b : Nat) : String :=
  "⟨" ++ String.intercalate "," ((List.range k).map fun i =>
    toString ((n >>> (b*i)) % (1 <<< b))) ++ "⟩"

def arrayText (n : Nat) (p : Decoder String) : Decoder String := do
  let mut a := #[]
  for _ in [:n] do a := a.push (← p)
  return "[" ++ String.intercalate "," a.toList ++ "]"

def traceText : Decoder String := do
  arrayText (← one) (do return tuple (← fixed 4) 6 4)

def recordText (k : Nat) : Decoder String := do
  let m := toString (sparse (← fixed (if k < 2 then 12 else 21)))
  if k == 0 then return "(" ++ m ++ ", " ++ (← traceText) ++ ")"
  if k == 2 then return "⟨" ++ m ++ ", " ++ (← traceText) ++ "⟩"
  let r ← fixed 4
  let head := "⟨" ++ m ++ ", " ++ tuple r 7 3 ++ ", "
  if k == 1 then
    let v ← arrayText (← one) (do
      return "(" ++ toString (← one) ++ ", " ++ (← traceText) ++ ")")
    return head ++ v ++ "⟩"
  return head ++ toString (r.testBit 21) ++ ", " ++ (← traceText) ++ "⟩"

def recordsText (k : Nat) : Decoder String := do
  let mut a := #[]
  let size := (← get).1.size
  for _ in [:size] do
    if (← get).2 ≥ size then break
    a := a.push (← recordText k)
  return "[" ++ String.intercalate "," a.toList ++ "]"

elab "records " k:num s:str : term <= expected => do
  let t := decode (recordsText k.getNat) s.getString
  match Parser.runParserCategory (← getEnv) `term t with
  | .error msg => throwError "{msg}"
  | .ok stx => elabTerm stx expected

def leafE (t : Nat) := mkApp (mkConst ``Tree.leaf) (mkRawNatLit t)
def branchE (i : Nat) (a b : Expr) := mkApp3 (mkConst ``Tree.branch) (mkRawNatLit i) a b
def stepE (b : Bool) (i t : Nat) (a : Expr) :=
  mkApp3 (mkConst (if b then ``Tree.yes else ``Tree.no)) (mkRawNatLit i) (mkRawNatLit t) a

partial def read8 : Decoder Expr := do
  let x ← variableNat
  let i := (x >>> 2) % 256
  if x%4 == 0 then return leafE (x >>> 2)
  if x%4 == 1 then return branchE i (← read8) (← read8)
  return stepE (x%4 == 2) i (x >>> 10) (← read8)

elab "eTree " s:str : term => return decode read8 s.getString

structure Product where
  old : Nat
  bit : Nat
  token : Nat
  deriving Inhabited

def groups : Array (Array Product) := Id.run do
  let mut out := #[]
  for p in [:256] do
    let xy := indices p 8
    if xy.length != 2 then continue
    for t in [:256] do
      if (p &&& t) != 0 then continue
      let tri := indices t 8
      if tri.length != 3 then continue
      let mut a := #[]
      for i in tri do
        let rest := t ^^^ (1 <<< i)
        let cd := indices rest 8
        let u := xy[0]! + 16*xy[1]! + 256*i + 32768 + 65536*cd[0]! + 1048576*cd[1]!
        a := a.push (Product.mk (p+rest) (1 <<< (p+(1 <<< i))) (u*8))
      out := out.push a
  return out

abbrev Rules := Array (Nat × Array Product)
def active (m : Nat) : Rules := Id.run do
  let mut a : Rules := #[]
  for group in groups do
    let mut r := 0
    for t in group do
      if m.testBit t.old then r := r ||| t.bit
    if r != 0 then a := a.push (r,group)
  return a.qsort fun i j => i.1 < j.1

def single (a : Nat) := a != 0 && (a &&& (a-1)) == 0

def witness (g : Array Product) (a : Nat) : Nat := Id.run do
  for t in g do
    if a == t.bit then return t.token
  return 0

abbrev Force := Bool × Nat × Nat
def wrap (ops : List Force) (e : Expr) :=
  ops.foldl (fun a t => stepE t.1 t.2.1 t.2.2 a) e

/-- A denotes one ordered pass through the three-term relations involving
the new vector. Duplicate masks have the same inference. All witnesses
are checked by gpCheck and no soundness property of this expander is used. -/
partial def visit9 (rules : Rules) (y n : Nat) : Decoder Expr := do
  let c ← one
  if c == 1 then return leafE (← variableNat)
  if c == 0 then
    let mut yes := y
    let mut no := n
    let mut ops : List Force := []
    for (r,g) in rules do
      let a := r ^^^ (r &&& no)
      if single a then
        let t := witness g a
        if a &&& yes != 0 then return wrap ops (leafE t)
        ops := (false,256+a.log2,t) :: ops
        no := no ||| a
      else
        let z := a &&& yes
        let b := a ^^^ z
        if single z && single b then
          ops := (true,256+b.log2,witness g z) :: ops
          yes := yes ||| b
    return wrap ops (← visit9 rules yes no)
  let ix ← if c < 4 then one else pure (c-4)
  let i := four[70+ix]!
  let d := 1 <<< (i-256)
  if c == 2 then return stepE true i (← variableNat) (← visit9 rules (y ||| d) n)
  if c == 3 then return stepE false i (← variableNat) (← visit9 rules y (n ||| d))
  return branchE i (← visit9 rules (y ||| d) n) (← visit9 rules y (n ||| d))

def read9 : Decoder Expr := do
  let rules := active (sparse (← fixed 12))
  let i ← one
  let j ← one
  visit9 rules ((1 <<< (four[70+i]!-256)) ||| (1 <<< (four[70+j]!-256))) 0

elab "nTree " s:str : term => return decode read9 s.getString
end Ququart.Packing
