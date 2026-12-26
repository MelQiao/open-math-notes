import CodeConstants

/-! # A uniform bound for the decimal encoding of an arbitrary cofactor -/

namespace DecimalFixedPoint.CodeNorm

open OeisA67599

variable {p e n : ℕ}

private theorem pos (p : ℕ) : 0 < cost p := by
  unfold cost
  split
  · rename_i h
    exact pow_pos (show 0<p by have := test_bound h; omega) _
  decide

private theorem large (hp : 2155 ≤ p) : (10*shift p)^2 ≤ p^3 := by
  rcases lt_or_ge p 10000 with h|h
  · have hd := (Nat.digits_length_le_iff (b:=10) (k:=4) (by decide) p).mpr h
    have ht : shift p ≤ 10^4 := Nat.pow_le_pow_right (by decide) hd
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 10 ht) 2).trans
      ((by decide : (10*10^4)^2 ≤ 2155^3).trans (Nat.pow_le_pow_left hp _))
  have ht := shift_le (by omega : 0 < p)
  calc
    _ ≤ (100*p)^2 := Nat.pow_le_pow_left (by omega) 2
    _ = 10000*p^2 := by ring
    _ ≤ p*p^2 := Nat.mul_le_mul_right _ h
    _ = _ := by ring

private theorem single (hp : p.Prime) : (10*shift p)^2 * cost p ≤ p^3 * gain p := by
  by_cases h : test p
  · rw [cost,gain,if_pos h,if_pos h,mul_comm]
    exact Nat.mul_le_mul_left _ (le_max_left _ _)
  rw [cost,gain,if_neg h,if_neg h,mul_one,mul_one]
  exact large (not_lt.mp (fun ht => h (accepted hp ht)))

theorem power_width (hp : 2 ≤ p) (he : 2 ≤ e) : (shift e)^2 ≤ 100*p^(e-2) := by
  by_cases h : e < 10
  · rw [shift_digit (by omega) h]
    exact Nat.le_mul_of_pos_right 100 (pow_pos (by omega) _)
  have hg : ∀ x : ℕ, 10 ≤ x → x^2 ≤ 2^(x-2) := by
    intro x hx
    induction x, hx using Nat.le_induction with
    | base => decide
    | succ x hx ih =>
      rw [show x+1-2=x-2+1 by omega, pow_succ 2]
      nlinarith
  calc
    _ ≤ (10*e)^2 := Nat.pow_le_pow_left (shift_le (by omega : 0 < e)) _
    _ = 100*e^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((hg e (by omega)).trans (Nat.pow_le_pow_left hp _))

private theorem part (hp : p.Prime) (he : 1 ≤ e) :
    (shift p * shift e)^2 * cost p ≤ (p^e)^3 * gain p := by
  have h : (shift e)^2 ≤ 100*(p^(e-1))^3 := by
    by_cases ht : e=1
    · subst e; rw [Nat.sub_self,pow_zero]; decide
    rw [← pow_mul]
    exact (power_width hp.two_le (by omega : 2 ≤ e)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by omega)))
  calc
    _ ≤ (shift p)^2 * (100*(p^(e-1))^3) * cost p := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = (p^(e-1))^3 * ((10*shift p)^2 * cost p) := by ring
    _ ≤ (p^(e-1))^3 * (p^3 * gain p) := Nat.mul_le_mul_left _ (single hp)
    _ = _ := by rw [← mul_assoc,← mul_pow,← pow_succ,Nat.sub_add_cancel he]

private theorem restrict (s : Finset ℕ) :
    (∏ p ∈ s, gain p) ≤ 10^154 * ∏ p ∈ s, cost p := by
  let t := s ∩ small
  have ht : t ⊆ small := Finset.inter_subset_right
  have ht' : t ⊆ s := Finset.inter_subset_left
  have up : (∏ p ∈ t, gain p) = ∏ p ∈ s, gain p := by
    apply Finset.prod_subset ht'
    intro p hp h
    have hx : ¬ test p := fun he => h (Finset.mem_inter.mpr
      ⟨hp,Finset.mem_range.mpr (test_bound he).2⟩)
    simp [gain,hx]
  have down : (∏ p ∈ t, cost p) = ∏ p ∈ s, cost p := by
    apply Finset.prod_subset ht'
    intro p hp h
    have hx : ¬ test p := fun he => h (Finset.mem_inter.mpr
      ⟨hp,Finset.mem_range.mpr (test_bound he).2⟩)
    simp [cost,hx]
  have h := allowance
  rw [← up,← down]
  rw [← Finset.prod_sdiff ht,← Finset.prod_sdiff (f:=cost) ht] at h
  have le : (∏ p ∈ small \ t, cost p) ≤ ∏ p ∈ small \ t, gain p := by
    apply Finset.prod_le_prod'
    intro p _
    by_cases h : test p <;> simp [cost,gain,h]
  apply Nat.le_of_mul_le_mul_left _ (Finset.prod_pos (s:=small \ t) (fun p _ => pos p))
  rw [mul_left_comm _ (10^154)]
  exact le_trans (Nat.mul_le_mul_right _ le) h

theorem below (hn : 2 ≤ n) : a n+1 ≤ ∏ p ∈ n.primeFactors, width n p := by
  have h := blocks_lt n n.primeFactorsList.dedup 0
  rw [zero_add,one_mul,← List.prod_toFinset _ (List.nodup_dedup _)] at h
  have h' : n.primeFactorsList.dedup.toFinset = n.primeFactors := by
    ext p
    simp only [Nat.primeFactors,List.mem_toFinset,List.mem_dedup]
  rw [h'] at h
  simp only [a,if_neg (not_lt.mpr hn),Nat.primeFactorsList_count_eq]
  exact h

theorem bound (hn : 1 ≤ n) : (a n+1)^2 ≤ 10^154 * n^3 := by
  by_cases he : n=1
  · subst n
    decide
  have h₂ : 2≤n := by omega
  have per (p : ℕ) (hp : p ∈ n.primeFactors) :
      width n p ^ 2 * cost p ≤ (p^n.factorization p)^3 * gain p :=
    part (Nat.prime_of_mem_primeFactors hp) (exponent_pos h₂ hp)
  have h := Finset.prod_le_prod' (s:=n.primeFactors) per
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_pow,Finset.prod_pow,
    ← Nat.prod_primeFactors_pow_factorization (by omega : n≠0)] at h
  apply Nat.le_of_mul_le_mul_right _ (Finset.prod_pos (s:=n.primeFactors) (fun p _ => pos p))
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (below h₂) 2)).trans
    (h.trans ((Nat.mul_le_mul_left _ (restrict _)).trans (le_of_eq (by rw [mul_left_comm,mul_assoc]))))

end DecimalFixedPoint.CodeNorm
