import GapCross
import GapWitness

/-! # A gap bound from lifted roots over a prime power -/

namespace DecimalFixedPoint.Gap

noncomputable section
open Polynomial

variable {p k N u g Δ : ℕ} [hp : Fact p.Prime]

private def low {R : Type*} [CommRing R] (f : R[X]) (u : ℕ) :=
  ∑ i ∈ Finset.range (u+1), monomial i (f.coeff i)

private theorem low_coeff {R : Type*} [CommRing R] {f : R[X]} {i : ℕ} :
    (low f u).coeff i = if i ≤ u then f.coeff i else 0 := by
  unfold low
  rw [finsetSum_coeff]
  simp [coeff_monomial]

private theorem size (hk : 0 < k) (S : Finset (ZMod (p^k)))
    (hη : ∀ η ∈ S, IsUnit η) (hs : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsUnit (a-b)) :
    S.card ≤ p-1 := by
  let φ : ZMod (p^k) →+* ZMod p := ZMod.castHom (dvd_pow_self _ hk.ne') _
  have hi : Set.InjOn φ ↑S := by
    intro a ha b hb he
    by_contra h
    exact ((hs a ha b hb h).map φ).ne_zero (by rw [map_sub,he,sub_self])
  have hn : 0 ∉ S.image φ := by
    intro hz
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hz
    exact ((hη a ha).map φ).ne_zero he
  have h := Finset.card_le_univ (insert 0 (S.image φ))
  rw [Finset.card_insert_of_notMem hn,Finset.card_image_of_injOn hi,ZMod.card] at h
  omega

/-- Even if the polynomial has nonunit leading coefficients, the two sides of
the gap need just one unit coefficient each. All divisibilities are modulo p^k. -/
theorem bound (hk : 0 < k) (f : (ZMod (p^k))[X]) (hN : f.natDegree ≤ N)
    (S : Finset (ZMod (p^k))) (m : ZMod (p^k) → ℕ)
    (hη : ∀ η ∈ S, IsUnit η) (hs : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsUnit (a-b))
    (ht : ∀ η ∈ S, (X-C η) ^ m η ∣ f)
    (hΔ : N ≤ Δ + ∑ η ∈ S, m η)
    (hu : ∃ i ≤ u, IsUnit (f.coeff i)) (hg : ∃ i, g ≤ i ∧ IsUnit (f.coeff i))
    (hz : ∀ i, u < i → i < g → f.coeff i = 0) :
    g ≤ u + Δ + (p-1) * max 1 (N / p^(k-1)) := by
  by_cases h : g ≤ u
  · omega
  have : Fact (1 < p^k) := ⟨one_lt_pow₀ hp.out.one_lt hk.ne'⟩
  have hu0 : ∃ i, IsUnit ((low f u).coeff i) := by
    obtain ⟨i,hi,hit⟩ := hu
    exact ⟨i,by rw [low_coeff,if_pos hi]; exact hit⟩
  have hf0 : ∃ i, u < i ∧ IsUnit (f.coeff i) := by
    obtain ⟨i,hi,hit⟩ := hg
    exact ⟨i,by omega,hit⟩
  have hl : (low f u).natDegree ≤ u := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [low_coeff,if_neg hi.not_ge]
  have hz' : X^g ∣ f-low f u := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [coeff_sub,low_coeff]
    split
    · exact sub_self _
    next hh => rw [hz i (by omega) hi,sub_zero]
  obtain ⟨j,hj,hb,hc⟩ := different hk _ _ hl hN hu0 hf0
  have hd := (roots S m hη hs ht hz' (cross_ne hc)).trans (cross_degree hl hN)
  have hcost : ∑ η ∈ S, m η ≤ (∑ η ∈ S, (m η-j)) + (p-1)*max 1 (N/p^(k-1)) := by
    calc
      _ ≤ ∑ η ∈ S, (m η - j + j) := Finset.sum_le_sum (fun _ _ => by omega)
      _ = (∑ η ∈ S, (m η-j)) + S.card*j := by
        rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul (size hk S hη hs) hb) _
  omega

#print axioms bound

end
end DecimalFixedPoint.Gap

