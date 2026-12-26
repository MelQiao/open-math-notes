import PeriodCost

/-! # Truncating the number of usable small divisors by a first moment -/

namespace DecimalFixedPoint.Sieve

open Finset

variable {ι κ : Type*} [DecidableEq ι]

/-- T is a family of allowed subsets, closed under deleting an element.
S records all the primes at which the root condition holds. -/
def choices (T : Finset (Finset ι)) (S : Finset ι) :=
  (T.filter fun D => D ⊆ S).card

private theorem omit_factor (T : Finset (Finset ι)) (p : ι) (S : Finset ι)
    (hT : ∀ D ∈ T, D.erase p ∈ T) :
    choices T S ≤ 2 * choices (T.filter fun D => p ∉ D) S := by
  let U := T.filter fun D => D ⊆ S
  let V := U.filter fun D => p ∉ D
  have h1 : (U.filter fun D => p ∈ D).card ≤ V.card := by
    apply card_le_card_of_injOn (fun D => D.erase p)
    · intro D h
      obtain ⟨hD, _⟩ := mem_filter.mp h
      obtain ⟨ht, hs⟩ := mem_filter.mp hD
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hT _ ht,(erase_subset _ _).trans hs⟩,
        notMem_erase _ _⟩
    · intro D hD E hE he
      have hd := (mem_filter.mp hD).2
      have he' := (mem_filter.mp hE).2
      change D.erase p = E.erase p at he
      rw [← insert_erase hd,he,insert_erase he']
  have h2 : V = ((T.filter fun D => p ∉ D).filter fun D => D ⊆ S) := by
    ext D
    simp only [V,U,mem_filter]
    tauto
  have h3 := card_filter_add_card_filter_not (s := U) (fun D => p ∈ D)
  change U.card ≤ 2 * ((T.filter fun D => p ∉ D).filter fun D => D ⊆ S).card
  rw [← h2]
  change _ + V.card = _ at h3
  omega

theorem choices_cap (T : Finset (Finset ι)) (S : Finset ι) :
    choices T S ≤ 2^S.card := by
  rw [← card_powerset]
  exact card_le_card fun _ h => mem_powerset.mpr (mem_filter.mp h).2

variable (T : Finset (Finset ι)) (Z : Finset κ) (S : κ → Finset ι)
  (I : Finset ι) (q : ι → ℝ) {e : ℝ}

/-- The distribution of roots for a new prime only has to be controlled
on intersections for sets omitting this prime. -/
theorem root_moment (hs : ∀ z ∈ Z, S z ⊆ I)
    (ht : ∀ p ∈ I, ∀ D ∈ T, D.erase p ∈ T)
    (hq : ∀ p ∈ I, 0 ≤ q p) (he : 0 ≤ e)
    (h : ∀ p ∈ I, ∀ D ∈ T, p ∉ D →
      (∑ z ∈ Z, if p ∈ S z ∧ D ⊆ S z then (1 : ℝ) else 0) ≤
      q p * (∑ z ∈ Z, if D ⊆ S z then (1 : ℝ) else 0) + e) :
    (∑ z ∈ Z, ((S z).card:ℝ) * choices T (S z)) ≤
      2 * ((∑ p ∈ I, q p) * (∑ z ∈ Z, (choices T (S z):ℝ)) +
        (I.card:ℝ)*T.card*e) := by
  have h1 (p : ι) (hp : p ∈ I) :
      (∑ z ∈ Z, if p ∈ S z then (choices T (S z):ℝ) else 0) ≤
        2 * (q p * (∑ z ∈ Z, (choices T (S z):ℝ)) + T.card*e) := by
    let A := T.filter fun D => p ∉ D
    calc
      _ ≤ 2 * ∑ z ∈ Z, ∑ D ∈ A, if p ∈ S z ∧ D ⊆ S z then (1 : ℝ) else 0 := by
        rw [mul_sum]
        apply sum_le_sum
        intro z _
        by_cases hz : p ∈ S z
        · simp only [hz,if_true,true_and,sum_boole]
          exact_mod_cast omit_factor T p (S z) (ht p hp)
        · simp [hz]
      _ ≤ 2 * ∑ D ∈ A, (q p*(∑ z ∈ Z, if D ⊆ S z then (1 : ℝ) else 0)+e) := by
        rw [sum_comm]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun D hD =>
          h p hp D (mem_filter.mp hD).1 (mem_filter.mp hD).2) (by norm_num)
      _ ≤ _ := by
        rw [sum_add_distrib,← mul_sum,sum_comm,sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (hq p hp)
          apply sum_le_sum
          intro z _
          rw [sum_boole]
          unfold choices
          exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast
            (show A.card ≤ T.card from card_le_card (filter_subset _ _))) he
  have h2 := sum_le_sum h1
  rw [sum_comm,← mul_sum,sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,← mul_assoc] at h2
  refine le_trans ?_ h2
  apply sum_le_sum
  intro z hz
  have ha : (I.filter fun p => p ∈ S z) = S z := by
    ext p
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hs z hz h,h⟩⟩
  rw [← sum_filter,ha,sum_const,nsmul_eq_mul]

/-- Discarding every parameter with many root primes first bounds the
cost of an arbitrary exceptional set using only its cardinality. -/
theorem trim_choices [DecidableEq κ] (E : Finset κ) (H : ℕ) :
    (H:ℝ) * (∑ z ∈ Z, (choices T (S z):ℝ)) ≤
      (H:ℝ) * (∑ z ∈ Z with (S z).card ≤ H ∧ z ∉ E, (choices T (S z):ℝ)) +
      (∑ z ∈ Z, ((S z).card:ℝ) * choices T (S z)) +
      (H:ℝ) * 2^H * E.card := by
  have hb : (∑ z ∈ Z, if z ∈ E then (H:ℝ)*2^H else 0) ≤ (H:ℝ)*2^H*E.card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (show (Z.filter fun z => z ∈ E).card ≤ E.card from
      card_le_card fun _ h => (mem_filter.mp h).2)
  refine le_trans ?_ (add_le_add_right hb _)
  rw [sum_filter,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  by_cases hh : (S z).card ≤ H
  · by_cases hz : z ∈ E
    · simp only [hz,hh,not_true_eq_false,and_false,if_false,if_true,mul_zero,zero_add]
      apply le_add_of_nonneg_of_le (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast (choices_cap T (S z)).trans (Nat.pow_le_pow_right (by decide) hh)
    · simp [hz,hh]
      positivity
  · have h' : (H:ℝ) ≤ (S z).card := by exact_mod_cast Nat.le_of_not_ge hh
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by split <;> positivity)
      (mul_le_mul_of_nonneg_right h' (by positivity))) (by split <;> positivity)

#print axioms trim_choices
#print axioms choices_cap
#print axioms root_moment

end DecimalFixedPoint.Sieve
