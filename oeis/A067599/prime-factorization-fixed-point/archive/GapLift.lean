import GapBound

/-! # A gap bound for products of linear factors with unit coefficients -/

namespace DecimalFixedPoint.Gap

noncomputable section
open Polynomial

variable {p k N u g Δ : ℕ} [hp : Fact p.Prime] {ι : Type*}

private theorem multiple (φ : ZMod (p^k) →+* ZMod p)
    {x : ZMod (p^k)} (h : φ x = 0) : (p : ZMod (p^k)) ∣ x := by
  have : NeZero (p^k) := ⟨(pow_pos hp.out.pos _).ne'⟩
  have he := ZMod.natCast_zmod_val x
  rw [← he,map_natCast,ZMod.natCast_eq_zero_iff] at h
  obtain ⟨m,hm⟩ := h
  exact ⟨m,by rw [← Nat.cast_mul,← hm,he]⟩

theorem cluster (φ : ZMod (p^k) →+* ZMod p)
    (a b : ι → ZMod (p^k)) (η : ZMod (p^k)) (I : Finset ι)
    (h : ∀ i ∈ I, φ (a i * η + b i) = 0) :
    (X - C η)^(I.card + 1 - k) ∣ ∏ i ∈ I, (C (a i) * X + C (b i)) := by
  classical
  suffices aux : ∀ t : ℕ, (X - C η)^(I.card + t + 1 - k) ∣
      C ((p : ZMod (p^k))^t) * ∏ i ∈ I, (C (a i) * X + C (b i)) by
    simpa using aux 0
  induction I using Finset.induction_on with
  | empty =>
    intro t
    by_cases ht : t < k
    · simp [Nat.sub_eq_zero_of_le ht]
    have hz : (p : ZMod (p^k))^k = 0 := by
      rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    rw [pow_eq_zero_of_le (le_of_not_gt ht) hz,map_zero,zero_mul]
    exact dvd_zero _
  | @insert i I hi ih =>
    intro t
    rw [Finset.card_insert_of_notMem hi,Finset.prod_insert hi]
    obtain ⟨z,hz⟩ := multiple φ (h i (Finset.mem_insert_self ..))
    have hv := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have he : C (a i) * X + C (b i) =
        (X-C η) * C (a i) + C (p : ZMod (p^k)) * C z := by
      rw [← map_mul,← hz,map_add,map_mul]
      ring
    rw [he]
    let P := ∏ j ∈ I, (C (a j) * X + C (b j))
    change _ ∣ _ * (_ * P)
    rw [show C ((p : ZMod (p^k)) ^ t) *
        (((X-C η)*C (a i) + C (p : ZMod (p^k)) * C z) * P) =
        ((X-C η)*(C ((p : ZMod (p^k)) ^ t)*P))*C (a i) +
          (C ((p : ZMod (p^k))^(t+1))*P)*C z by
      rw [pow_succ,map_mul]
      ring]
    apply dvd_add
    · apply dvd_mul_of_dvd_left
      apply dvd_trans (pow_dvd_pow _ (show I.card+1+t+1-k ≤ I.card+t+1-k+1 by omega))
      rw [pow_succ']
      exact mul_dvd_mul_left _ (hv t)
    · rw [show I.card + 1 + t + 1 - k = I.card + (t+1) + 1 - k by omega]
      exact dvd_mul_of_dvd_left (hv (t+1)) _



theorem split_bound (hk : 0 < k) (f : (ZMod (p^k))[X]) (hN : f.natDegree ≤ N)
    (I : Finset ι) (a b : ι → ZMod (p^k))
    (ha : ∀ i ∈ I, IsUnit (a i)) (hb : ∀ i ∈ I, IsUnit (b i))
    (ht : (∏ i ∈ I, (C (a i) * X + C (b i))) ∣ f) (hΔ : N ≤ Δ + I.card)
    (hu : ∃ i ≤ u, IsUnit (f.coeff i)) (hg : ∃ i, g ≤ i ∧ IsUnit (f.coeff i))
    (hz : ∀ i, u < i → i < g → f.coeff i = 0) :
    g ≤ u + (Δ + (p-1)*(k-1)) + (p-1) * max 1 (N / p^(k-1)) := by
  classical
  let φ : ZMod (p^k) →+* ZMod p := ZMod.castHom (dvd_pow_self _ hk.ne') _
  let lift (x : ZMod p) : ZMod (p^k) := x.val
  have sec (x : ZMod p) : φ (lift x) = x := by
    unfold lift
    rw [map_natCast,ZMod.natCast_zmod_val]
  let r (i : ι) := -φ (b i) / φ (a i)
  let V : Finset (ZMod p) := Finset.univ.erase 0
  let S := V.image lift
  let J (x : ZMod p) := I.filter (fun i => r i = x)
  let m (η : ZMod (p^k)) := (J (φ η)).card + 1 - k
  have hv (i : ι) (hi : i ∈ I) : r i ∈ V := by
    exact Finset.mem_erase.mpr ⟨div_ne_zero (neg_ne_zero.mpr ((hb i hi).map φ).ne_zero)
      ((ha i hi).map φ).ne_zero,Finset.mem_univ _⟩
  have hi : Function.Injective lift := Function.LeftInverse.injective (g := φ) sec
  apply bound hk f hN S m _ _ _ _ hu hg hz
  · intro η hη
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hη
    exact of_reduced hk φ _ (by rw [sec]; exact (Finset.mem_erase.mp hx).1)
  · intro x hx y hy hxy
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hy
    apply of_reduced hk φ
    rw [map_sub,sec,sec]
    exact sub_ne_zero.mpr (fun h => hxy (congrArg lift h))
  · intro η _
    refine dvd_trans (cluster φ a b η (J (φ η)) ?_)
      ((Finset.prod_dvd_prod_of_subset _ I _ (Finset.filter_subset ..)).trans ht)
    intro i h
    obtain ⟨hi',he⟩ := Finset.mem_filter.mp h
    rw [map_add,map_mul,← he]
    unfold r
    rw [mul_div_cancel₀ _
      ((ha i hi').map φ).ne_zero,neg_add_cancel]
  · have hs : ∑ x ∈ V, (J x).card = I.card := by
      simpa only [J,Finset.sum_const,smul_eq_mul,mul_one]
        using Finset.sum_fiberwise_of_maps_to hv (fun _ => (1 : ℕ))
    have hV : V.card = p-1 := by
      unfold V
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ,ZMod.card]
    have hh : I.card ≤ (∑ η ∈ S, m η) + (p-1)*(k-1) := by
      rw [← hs,Finset.sum_image hi.injOn,← hV]
      have he : V.card*(k-1) = ∑ _ ∈ V, (k-1) := by rw [Finset.sum_const,smul_eq_mul]
      rw [he,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x _
      unfold m
      rw [sec]
      omega
    omega

#print axioms split_bound

end
end DecimalFixedPoint.Gap

