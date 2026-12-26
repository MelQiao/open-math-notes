import PeriodCost
import Mathlib.Data.Nat.Factorization.LCM

/-! # The loss from common factors between prefix products -/

namespace DecimalFixedPoint.Fiber

open Finset

private theorem gcd_product {ι : Type*} {S : Finset ι} {M : ι → ℕ} {a : ℕ}
    (ha : 0 < a) (h : ∀ i ∈ S, 0 < M i) :
    a.gcd (∏ i ∈ S, M i) ∣ ∏ i ∈ S, a.gcd (M i) := by
  have hg (i : ι) (_ : i ∈ S) := Nat.gcd_pos_of_pos_left (M i) ha
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left ha.ne')
    (prod_pos hg).ne', Nat.factorization_gcd ha.ne' (prod_pos h).ne',
    Nat.factorization_prod (fun i hi => (h i hi).ne'),
    Nat.factorization_prod (fun i hi => (hg i hi).ne')]
  intro p
  rw [Finsupp.inf_apply,Finsupp.finsetSum_apply,Finsupp.finsetSum_apply]
  by_cases hex : ∃ i ∈ S, a.factorization p ≤ (M i).factorization p
  · obtain ⟨i,hi,hi'⟩ := hex
    refine le_trans ?_ (single_le_sum (f := fun j => (a.gcd (M j)).factorization p)
      (fun j _ => Nat.zero_le _) hi)
    rw [Nat.factorization_gcd ha.ne' (h i hi).ne',Finsupp.inf_apply,inf_eq_left.mpr hi']
    exact inf_le_left
  · push Not at hex
    refine le_trans inf_le_right (sum_le_sum fun i hi => ?_)
    rw [Nat.factorization_gcd ha.ne' (h i hi).ne',Finsupp.inf_apply,inf_eq_right.mpr
      (hex i hi).le]

variable {ι : Type*} (S : Finset ι) (M : ι → ℕ) {N B : ℕ}

private theorem common_bound (hN : 0 < N)
    (hM : ∀ i ∈ S, M i ∣ N)
    (hB : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (M i).gcd (M j) ≤ B) :
    (∏ i ∈ S, M i) ≤ N.gcd (∏ i ∈ S, M i) * B^(S.card.choose 2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have ha := hM i (mem_insert_self ..)
    have hp := Nat.pos_of_dvd_of_pos ha hN
    have hs (j) (hj : j ∈ S) := hM j (mem_insert_of_mem hj)
    have hm (j) (hj : j ∈ S) := Nat.pos_of_dvd_of_pos (hs j hj) hN
    have h1 := ih hs (fun j hj k hk => hB j (mem_insert_of_mem hj)
      k (mem_insert_of_mem hk))
    let P := ∏ j ∈ S, M j
    let D := N.gcd P
    have h2 : (M i).lcm D ∣ N.gcd (M i * P) :=
      Nat.dvd_gcd (Nat.lcm_dvd ha (Nat.gcd_dvd_left _ _))
        (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _))
    have h3 : (M i).gcd D ∣ ∏ j ∈ S, (M i).gcd (M j) :=
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans
        (Nat.gcd_dvd_right N P))).trans (gcd_product hp hm)
    have h4 : (M i).gcd D ≤ B^S.card := by
      apply le_trans (Nat.le_of_dvd
        (prod_pos (fun j _ => Nat.gcd_pos_of_pos_left (M j) hp)) h3)
      exact S.prod_le_pow_card _ _ (fun j hj => hB i (mem_insert_self ..)
        j (mem_insert_of_mem hj) (by rintro rfl; contradiction))
    have h5 : M i * D ≤ B^S.card * N.gcd (M i * P) := by
      rw [← Nat.gcd_mul_lcm]
      exact Nat.mul_le_mul h4 (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hN) h2)
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.choose_succ_succ S.card 1,
      Nat.choose_one_right,pow_add]
    refine (Nat.mul_le_mul_left (M i) h1).trans ?_
    change M i * (D * B^(S.card.choose 2)) ≤ N.gcd (M i * P) * _
    rw [← mul_assoc,← mul_assoc,mul_comm (N.gcd _)]
    exact Nat.mul_le_mul_right _ h5

theorem product_cost (hN : 0 < N) (hM : ∀ i ∈ S, M i ∣ N)
    (hB : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (M i).gcd (M j) ≤ B) :
    (∏ i ∈ S, M i) ≤ N * B^(S.card.choose 2) :=
  (common_bound S M hN hM hB).trans
    (Nat.mul_le_mul_right _ (Nat.le_of_dvd hN (Nat.gcd_dvd_left _ _)))

#print axioms product_cost

end DecimalFixedPoint.Fiber
