import SieveGram

/-! # A dual large sieve for points ranked by their separation -/

namespace DecimalFixedPoint.Sieve

open Finset ComplexConjugate

variable {ι : Type*} [DecidableEq ι]

/-- The other frequencies can be ranked separately for each row.
The first rank is zero. The bound is uniform in the length of the sum. -/
theorem ranked_sieve (I : Finset ι) (a z : ι → ℂ) (N : ℕ) (D : ℝ)
    (rank : ι → ι → ℕ) (hd : 0 ≤ D) (hz : ∀ i ∈ I, ‖z i‖ = 1)
    (hi : ∀ i ∈ I, Set.InjOn (rank i) ↑(I.erase i))
    (hr : ∀ i ∈ I, ∀ k ∈ I.erase i, rank i k < I.card)
    (hs : ∀ i ∈ I, ∀ k ∈ I.erase i, (rank i k:ℝ) + 1 ≤
      D * ‖z i * conj (z k) - 1‖) :
    ∑ j ∈ range N, ‖∑ i ∈ I, a i * (z i)^j‖^2 ≤
      ((N:ℝ) + ∑ m ∈ range I.card, 2*D/((m:ℝ)+1)) * ∑ i ∈ I, ‖a i‖^2 := by
  apply dual_gram I (range N) a (fun i j => (z i)^j)
  intro i h
  rw [← I.sum_erase_add _ h, add_comm]
  refine add_le_add ?_ ?_
  · apply (norm_sum_le _ _).trans
    simp [norm_pow, hz i h]
  · let b := fun m : ℕ => 2*D/((m:ℝ)+1)
    have ht : (I.erase i).image (rank i) ⊆ range I.card := by
      intro m hm
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
      exact mem_range.mpr (hr i h k hk)
    have hu := sum_le_sum_of_subset_of_nonneg (f := b) ht
      (fun m _ _ => by dsimp only [b]; positivity)
    rw [sum_image (hi i h)] at hu
    apply le_trans _ hu
    refine sum_le_sum fun k hk => ?_
    simp only [map_pow, ← mul_pow]
    let w := z i * conj (z k)
    have hw : ‖w‖ = 1 := by
      simp only [w, norm_mul, Complex.norm_conj, hz i h,
        hz k (mem_of_mem_erase hk), one_mul]
    apply (le_div_iff₀ (by positivity : 0 < (rank i k : ℝ) + 1)).mpr
    calc
      _ ≤ ‖∑ j ∈ range N, w^j‖ * (D * ‖w - 1‖) :=
        mul_le_mul_of_nonneg_left (hs i h k hk) (norm_nonneg _)
      _ = (‖∑ j ∈ range N, w^j‖ * ‖w - 1‖) * D := by ring
      _ ≤ 2 * D := mul_le_mul_of_nonneg_right (geometric_spacing w hw N) hd

#print axioms ranked_sieve

end DecimalFixedPoint.Sieve
