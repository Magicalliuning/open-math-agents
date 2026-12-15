import OMAReductions.R_oeis_a246810_R1

/-! Finite verification of Firoozbakht's inequality. Kourbatov (2015)
verified a much larger numerical range. An earlier Lean proof of the
3,000-row step was described in open-math-agents PR 140706 by ehsanmok.
Here a single scan counts primes and compares each successive pair. -/

namespace FiroozbakhtScan
open OMA.S_oeis_a246810


/-- Every integer from 2 through 199 is divisible by a listed trial divisor. -/
private def bases : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,
  79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199]

private def trial (k : ℕ) : Bool :=
  if k < 40000 then decide (2 ≤ k) && bases.all fun d => decide (k=d ∨ k%d ≠ 0)
  else decide k.Prime

private theorem trial_eq (k : ℕ) : trial k = decide k.Prime := by
  unfold trial
  split_ifs with bound
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    constructor
    · rintro ⟨hk,hdiv⟩
      by_contra hnp
      let m := k.minFac
      have pm : m.Prime := Nat.minFac_prime (by omega)
      have ds : m^2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
      have small : m < 200 := by
        by_contra! h
        have e := Nat.pow_le_pow_left h 2
        omega
      have cov : ∀ i : Fin 200, 2 ≤ i.val → bases.any (fun d => decide (2 ≤ d ∧ d ∣ i.val)) = true := by
        decide +kernel
      obtain ⟨d,hd,hh⟩ := List.any_eq_true.mp (cov ⟨m,small⟩ pm.two_le)
      have fact : 2 ≤ d ∧ d ∣ m := of_decide_eq_true hh
      obtain ⟨d2,dm⟩ := fact
      have de : d=m := by rcases (Nat.dvd_prime pm).mp dm with h|h <;> omega
      have mk : m ∣ k := Nat.minFac_dvd k
      rcases hdiv d hd with e|e
      · have eq : k=m := e.trans de
        have : k.Prime := eq ▸ pm
        contradiction
      · apply e
        exact Nat.mod_eq_zero_of_dvd (by simpa only [de] using mk)
    · intro prime
      refine ⟨prime.two_le,?_⟩
      intro d hd
      by_cases h : k%d=0
      · have diff := (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero h)
        have ge : ∀ d ∈ bases, 2 ≤ d := by decide +kernel
        have := ge _ hd
        exact Or.inl (by omega)
      · exact Or.inr h
  · rfl

/-- At scale S, round each multiplication up. The bit count is an explicit
bound on the exponent, so evaluation uses structural recursion. -/
private def upper (S A : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => S
  | bits+1,n =>
    if n=0 then S else
    let u := upper S A bits (n/2)
    let v := u*u/S+1
    if n%2=0 then v else v*A/S+1

private theorem round_up (x d : ℕ) (hd : 0 < d) : x ≤ (x/d+1)*d := by
  have eq := Nat.mod_add_div x d
  have lt := Nat.mod_lt x hd
  nlinarith only [eq,lt]

private theorem scaled_mul {s : ℕ} (hs : 0 < s) (u v : ℕ) :
    ((u:ℝ)/s)*((v:ℝ)/s) ≤ ((u*v/s+1:ℕ):ℝ)/s := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have le : (u:ℝ)*v ≤ ((u*v/s+1:ℕ):ℝ)*s := by exact_mod_cast round_up (u*v) s hs
  calc
    _ = ((u:ℝ)*v/s)/s := by ring
    _ ≤ _ := (div_le_div_iff_of_pos_right hs').mpr ((div_le_iff₀ hs').mpr le)

private theorem upper_sound {s A : ℕ} (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x) (hA : x ≤ (A:ℝ)/s)
    (bits n : ℕ) (hlen : n < 2^bits) : x^n ≤ ((upper s A bits n:ℕ):ℝ)/s := by
  have hsp : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  induction bits generalizing n with
  | zero =>
    have hn : n=0 := by simpa using hlen
    simp [hn,upper,hsp]
  | succ k ih =>
    by_cases hn : n=0
    · simp [hn,upper,hsp]
    have hchild := ih (n/2) (by rw [pow_succ] at hlen; omega)
    let u := upper s A k (n/2)
    let v := u*u/s+1
    have hsq : x^(n/2)*x^(n/2) ≤ (v:ℝ)/s :=
      (mul_le_mul hchild hchild (pow_nonneg hx _) (by positivity)).trans (scaled_mul hs u u)
    rw [upper,if_neg hn]
    by_cases even : n%2=0
    · rw [if_pos even]
      calc
        _ = x^(n/2)*x^(n/2) := by rw [←pow_add]; congr 1; omega
        _ ≤ _ := hsq
    · rw [if_neg even]
      calc
        _ = x^(n/2)*x^(n/2)*x := by rw [←pow_add,←pow_succ]; congr 1; omega
        _ ≤ ((v:ℝ)/s)*((A:ℝ)/s) := mul_le_mul hsq hA hx (by positivity)
        _ ≤ _ := scaled_mul hs v A

/-- Twelve bits suffice for every exponent in the certified range. -/
private def rowOK (n a b : ℕ) : Prop :=
  0 < a ∧ n < 4096 ∧ upper 65536 (b*65536/a+1) 12 n < a*65536

private instance (n a b : ℕ) : Decidable (rowOK n a b) := by unfold rowOK; infer_instance

private theorem row_sound {a b n : ℕ} (h : rowOK n a b) : b^n < a^(n+1) := by
  obtain ⟨ha,hlen,hup⟩ := h
  have hap : (0:ℝ) < a := by exact_mod_cast ha
  let A := b*65536/a+1
  have rr : (b:ℝ)*65536 ≤ (A:ℝ)*a := by exact_mod_cast round_up (b*65536) a ha
  have base : (b:ℝ)/a ≤ (A:ℝ)/65536 := (div_le_div_iff₀ hap (by norm_num)).mpr rr
  have est := upper_sound (s:=65536) (by decide) (by positivity) base 12 n hlen
  have hu : ((upper 65536 A 12 n:ℕ):ℝ) < (a:ℝ)*65536 := by exact_mod_cast hup
  have hlt : ((b:ℝ)/a)^n < a := est.trans_lt ((div_lt_iff₀ (by norm_num)).mpr hu)
  rw [div_pow,div_lt_iff₀ (pow_pos hap _)] at hlt
  have hh : (b:ℝ)^n < (a:ℝ)^(n+1) := by simpa [pow_succ,mul_comm] using hlt
  exact_mod_cast hh

private theorem real_bound {a b n : ℕ} (hn : 0 < n) (h : b^n < a^(n+1)) :
    (b:ℝ) < (a:ℝ)^(1+1/(n:ℝ)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h' : (b:ℝ)^n < (a:ℝ)^(n+1) := by exact_mod_cast h
  have hon := Real.rpow_lt_rpow (by positivity) h' (by positivity : 0 < 1/(n:ℝ))
  rw [←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_mul (by positivity),
    ←Real.rpow_mul (by positivity)] at hon
  have h1 : (n:ℝ)*(1/n)=1 := by field_simp
  have h2 : ((n+1:ℕ):ℝ)*(1/n)=1+1/n := by push_cast; field_simp
  simpa only [h1,h2,Real.rpow_one] using hon

/-- Scan a block of consecutive integers, returning the rank and value of
its last prime after checking each newly completed prime interval. -/
private def walk : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, rank, last, _ => some (rank,last)
  | fuel+1, rank, last, k =>
    if trial k then
      if rowOK rank last k then walk fuel (rank+1) k (k+1) else none
    else walk fuel rank last (k+1)

private def Wanted (m : ℕ) : Prop :=
  ∃ v : ℕ, v.Prime ∧ pr m < v ∧ (v:ℝ) < (pr m:ℝ)^(1+1/(m:ℝ))

private def State (n a k : ℕ) : Prop :=
  0 < n ∧ pr n=a ∧ a < k ∧ Nat.count Nat.Prime k=n ∧ ∀ m, 1 ≤ m → m < n → Wanted m

private theorem extend {fuel n a k j b : ℕ} (st : State n a k)
    (ok : walk fuel n a k=some (j,b)) : State j b (k+fuel) := by
  induction fuel generalizing n a k with
  | zero =>
    simp [walk] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simpa using st
  | succ fuel ih =>
    obtain ⟨pos,prev,before,cnt,done⟩ := st
    by_cases hk : k.Prime
    · by_cases row : rowOK n a k
      · simp [walk,trial_eq,hk,row] at ok
        have ns : State (n+1) k (k+1) := by
          refine ⟨by omega,?_,by omega,?_,?_⟩
          · simpa [pr,←cnt] using (Nat.nth_count hk)
          · rw [Nat.count_succ,cnt,if_pos hk]
          · intro m hm hmn
            by_cases e : m=n
            · subst m
              exact ⟨k,hk,by rwa [prev],by rw [prev]; exact real_bound pos (row_sound row)⟩
            · exact done m hm (by omega)
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih ns ok
      · simp [walk,trial_eq,hk,row] at ok
    · simp [walk,trial_eq,hk] at ok
      have ns : State n a (k+1) :=
        ⟨pos,prev,by omega,by rw [Nat.count_succ,cnt,if_neg hk,add_zero],done⟩
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih ns ok

/-- Each subsequent checkpoint is verified from the preceding endpoint. -/
private theorem initial : State 1 2 3 :=
  ⟨by decide,Nat.nth_prime_zero_eq_two,by decide,by decide +kernel,by omega⟩

set_option maxRecDepth 16000 in
private theorem upto1003 : State 168 997 1003 :=
  extend initial (by decide +kernel : walk 1000 1 2 3 = some (168,997))

set_option maxRecDepth 16000 in
private theorem upto2003 : State 303 1999 2003 :=
  extend upto1003 (by decide +kernel : walk 1000 168 997 1003 = some (303,1999))

set_option maxRecDepth 16000 in
private theorem upto3003 : State 431 3001 3003 :=
  extend upto2003 (by decide +kernel : walk 1000 303 1999 2003 = some (431,3001))

set_option maxRecDepth 16000 in
private theorem upto4003 : State 551 4001 4003 :=
  extend upto3003 (by decide +kernel : walk 1000 431 3001 3003 = some (551,4001))

set_option maxRecDepth 16000 in
private theorem upto5003 : State 669 4999 5003 :=
  extend upto4003 (by decide +kernel : walk 1000 551 4001 4003 = some (669,4999))

set_option maxRecDepth 16000 in
private theorem upto6003 : State 783 5987 6003 :=
  extend upto5003 (by decide +kernel : walk 1000 669 4999 5003 = some (783,5987))

set_option maxRecDepth 16000 in
private theorem upto7003 : State 901 7001 7003 :=
  extend upto6003 (by decide +kernel : walk 1000 783 5987 6003 = some (901,7001))

set_option maxRecDepth 16000 in
private theorem upto8003 : State 1007 7993 8003 :=
  extend upto7003 (by decide +kernel : walk 1000 901 7001 7003 = some (1007,7993))

set_option maxRecDepth 16000 in
private theorem upto9003 : State 1118 9001 9003 :=
  extend upto8003 (by decide +kernel : walk 1000 1007 7993 8003 = some (1118,9001))

set_option maxRecDepth 16000 in
private theorem upto10003 : State 1229 9973 10003 :=
  extend upto9003 (by decide +kernel : walk 1000 1118 9001 9003 = some (1229,9973))

set_option maxRecDepth 16000 in
private theorem upto11003 : State 1335 10993 11003 :=
  extend upto10003 (by decide +kernel : walk 1000 1229 9973 10003 = some (1335,10993))

set_option maxRecDepth 16000 in
private theorem upto12003 : State 1438 11987 12003 :=
  extend upto11003 (by decide +kernel : walk 1000 1335 10993 11003 = some (1438,11987))

set_option maxRecDepth 16000 in
private theorem upto13003 : State 1548 13001 13003 :=
  extend upto12003 (by decide +kernel : walk 1000 1438 11987 12003 = some (1548,13001))

set_option maxRecDepth 16000 in
private theorem upto14003 : State 1652 13999 14003 :=
  extend upto13003 (by decide +kernel : walk 1000 1548 13001 13003 = some (1652,13999))

set_option maxRecDepth 16000 in
private theorem upto15003 : State 1754 14983 15003 :=
  extend upto14003 (by decide +kernel : walk 1000 1652 13999 14003 = some (1754,14983))

set_option maxRecDepth 16000 in
private theorem upto16003 : State 1863 16001 16003 :=
  extend upto15003 (by decide +kernel : walk 1000 1754 14983 15003 = some (1863,16001))

set_option maxRecDepth 16000 in
private theorem upto17003 : State 1960 16993 17003 :=
  extend upto16003 (by decide +kernel : walk 1000 1863 16001 16003 = some (1960,16993))

set_option maxRecDepth 16000 in
private theorem upto18003 : State 2064 17989 18003 :=
  extend upto17003 (by decide +kernel : walk 1000 1960 16993 17003 = some (2064,17989))

set_option maxRecDepth 16000 in
private theorem upto19003 : State 2159 19001 19003 :=
  extend upto18003 (by decide +kernel : walk 1000 2064 17989 18003 = some (2159,19001))

set_option maxRecDepth 16000 in
private theorem upto20003 : State 2262 19997 20003 :=
  extend upto19003 (by decide +kernel : walk 1000 2159 19001 19003 = some (2262,19997))

set_option maxRecDepth 16000 in
private theorem upto21003 : State 2361 21001 21003 :=
  extend upto20003 (by decide +kernel : walk 1000 2262 19997 20003 = some (2361,21001))

set_option maxRecDepth 16000 in
private theorem upto22003 : State 2464 21997 22003 :=
  extend upto21003 (by decide +kernel : walk 1000 2361 21001 21003 = some (2464,21997))

set_option maxRecDepth 16000 in
private theorem upto23003 : State 2564 22993 23003 :=
  extend upto22003 (by decide +kernel : walk 1000 2464 21997 22003 = some (2564,22993))

set_option maxRecDepth 16000 in
private theorem upto24003 : State 2669 24001 24003 :=
  extend upto23003 (by decide +kernel : walk 1000 2564 22993 23003 = some (2669,24001))

set_option maxRecDepth 16000 in
private theorem upto25003 : State 2762 24989 25003 :=
  extend upto24003 (by decide +kernel : walk 1000 2669 24001 24003 = some (2762,24989))

set_option maxRecDepth 16000 in
private theorem upto26003 : State 2860 25999 26003 :=
  extend upto25003 (by decide +kernel : walk 1000 2762 24989 25003 = some (2860,25999))

set_option maxRecDepth 16000 in
private theorem upto27003 : State 2961 26993 27003 :=
  extend upto26003 (by decide +kernel : walk 1000 2860 25999 26003 = some (2961,26993))

set_option maxRecDepth 16000 in
private theorem upto28003 : State 3056 28001 28003 :=
  extend upto27003 (by decide +kernel : walk 1000 2961 26993 27003 = some (3056,28001))

set_option maxRecDepth 16000 in
private theorem upto29003 : State 3153 28979 29003 :=
  extend upto28003 (by decide +kernel : walk 1000 3056 28001 28003 = some (3153,28979))

set_option maxRecDepth 16000 in
private theorem upto30003 : State 3245 29989 30003 :=
  extend upto29003 (by decide +kernel : walk 1000 3153 28979 29003 = some (3245,29989))

set_option maxRecDepth 16000 in
private theorem upto31003 : State 3340 30983 31003 :=
  extend upto30003 (by decide +kernel : walk 1000 3245 29989 30003 = some (3340,30983))

set_option maxRecDepth 16000 in
private theorem upto32003 : State 3432 31991 32003 :=
  extend upto31003 (by decide +kernel : walk 1000 3340 30983 31003 = some (3432,31991))

set_option maxRecDepth 16000 in
private theorem upto33003 : State 3538 32999 33003 :=
  extend upto32003 (by decide +kernel : walk 1000 3432 31991 32003 = some (3538,32999))

set_option maxRecDepth 16000 in
private theorem upto34003 : State 3638 33997 34003 :=
  extend upto33003 (by decide +kernel : walk 1000 3538 32999 33003 = some (3638,33997))

set_option maxRecDepth 16000 in
private theorem upto35003 : State 3732 34981 35003 :=
  extend upto34003 (by decide +kernel : walk 1000 3638 33997 34003 = some (3732,34981))

set_option maxRecDepth 16000 in
private theorem upto36003 : State 3824 35999 36003 :=
  extend upto35003 (by decide +kernel : walk 1000 3732 34981 35003 = some (3824,35999))

set_option maxRecDepth 16000 in
private theorem upto37003 : State 3923 36997 37003 :=
  extend upto36003 (by decide +kernel : walk 1000 3824 35999 36003 = some (3923,36997))

set_option maxRecDepth 16000 in
private theorem upto37832 : State 4001 37831 37832 :=
  extend upto37003 (by decide +kernel : walk 829 3923 36997 37003 = some (4001,37831))

theorem first4000 (m : ℕ) (hm : 1 ≤ m) (hi : m ≤ 4000) : Wanted m :=
  upto37832.2.2.2.2 m hm (by omega)

end FiroozbakhtScan

theorem OMA.solution : OMA.R_oeis_a246810_R1.H1 := by
  intro n hn hlim
  exact FiroozbakhtScan.first4000 n hn (by omega)
