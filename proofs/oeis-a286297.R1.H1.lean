import OMAReductions.R_oeis_a286297_R1

/-! The greedy rule in A286297 excludes a value as soon as an earlier
conflicting cell has used it. We apply this rule to the three line families
in the reduction by @perturbedmuffin. -/

open OMA.S_oeis_a286297

private def index (r : ℕ) (c : ℤ) : ℕ := ((r : ℤ)^2+r+c).toNat

private lemma recover {r : ℕ} {c : ℤ} (hc : |c| ≤ (r : ℤ)) :
    cell (index r c) = (r,c) := by
  obtain ⟨low,high⟩ := abs_le.mp hc
  have pos : 0 ≤ (r : ℤ)^2+r+c := by nlinarith [sq_nonneg (r : ℤ)]
  have cast : (index r c : ℤ) = (r : ℤ)^2+r+c := Int.toNat_of_nonneg pos
  have lowIndex : r^2 ≤ index r c := by
    exact_mod_cast (show (r : ℤ)^2 ≤ (index r c : ℤ) by rw [cast]; omega)
  have highIndex : index r c < (r+1)^2 := by
    exact_mod_cast (show (index r c : ℤ) < ((r : ℤ)+1)^2 by rw [cast]; nlinarith)
  have row : (index r c).sqrt = r := Nat.le_antisymm
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr highIndex)) (Nat.le_sqrt'.mpr lowIndex)
  simp only [cell,row,cast]
  congr 1
  ring

private lemma earlier {i j : ℕ} (lt : i < j) : (cell i,a i) ∈ fill j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i=j
    · subst j
      simp [fill,a]
    · exact List.mem_cons_of_mem _ (ih (by omega))

private lemma different {i j : ℕ} (lt : i < j) (conflict : Conflict (cell j) (cell i)) :
    a i ≠ a j := by
  classical
  let L := fill j
  let upper := L.toFinset.sup (fun e => e.2)
  have available : {v : ℕ | ∀ e ∈ L, Conflict (cell j) e.1 → e.2 ≠ v}.Nonempty := by
    refine ⟨upper+1,fun e he _ => ?_⟩
    exact Nat.ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f:=fun t => t.2) (List.mem_toFinset.mpr he)))
  exact (Nat.sInf_mem available) (cell i,a i) (earlier lt) conflict

private lemma symmetric_conflict {p q : ℕ × ℤ} (h : Conflict p q) : Conflict q p := by
  rcases h with h|h|h|h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr h.symm))

private lemma equal_row {r s : ℕ} {c d : ℤ} (hc : |c| ≤ (r : ℤ)) (hd : |d| ≤ (s : ℤ))
    (h : Conflict (r,c) (s,d)) (equal : V r c = V s d) : r=s := by
  have aligned : Conflict (cell (index r c)) (cell (index s d)) := by
    rwa [recover hc,recover hd]
  have ij : index r c = index s d := by
    rcases lt_trichotomy (index r c) (index s d) with lt|eq|gt
    · exact False.elim (different lt (symmetric_conflict aligned) equal)
    · exact eq
    · exact False.elim (different gt aligned equal.symm)
  have pair := congrArg cell ij
  rw [recover hc,recover hd] at pair
  exact congrArg Prod.fst pair

theorem OMA.solution : OMA.R_oeis_a286297_R1.H1 := by
  refine ⟨?_,?_,?_⟩
  · intro c r hr s hs eq
    exact equal_row hr hs (Or.inr (Or.inl rfl)) eq
  · intro d _ r hr s hs eq
    apply equal_row hr hs _ eq
    exact Or.inr (Or.inr (Or.inl (by dsimp; ring)))
  · intro d _ r hr s hs eq
    apply equal_row hr hs _ eq
    exact Or.inr (Or.inr (Or.inr (by dsimp; ring)))
