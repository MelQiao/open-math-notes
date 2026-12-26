import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

/-! # Bounds for a product relative to the least common multiple -/

namespace DecimalFixedPoint.Overlap

open Finset

variable {F : ℕ → ℕ} {S T : Finset ℕ} {K u v w a b : ℕ}

private theorem take_lcm (hd : a ∣ b) (h : ∀ i ∈ S, a*F i ∣ b) : a*S.lcm F ∣ b := by
  obtain ⟨c,rfl⟩ := hd
  by_cases ha : a = 0
  · simp [ha]
  apply mul_dvd_mul_left
  exact lcm_dvd_iff.mpr fun i hi => (mul_dvd_mul_iff_left ha).mp (h i hi)

/-- If every cross pair has gcd dividing K, then so do the two lcms. -/
theorem cross (h : ∀ i ∈ S, ∀ j ∈ T, Nat.gcd (F i) (F j) ∣ K) :
    S.lcm F * T.lcm F ∣ K * (S ∪ T).lcm F := by
  have hs (i : ℕ) (hi : i ∈ S) : F i ∣ (S ∪ T).lcm F := dvd_lcm (mem_union_left _ hi)
  have ht (j : ℕ) (hj : j ∈ T) : F j ∣ (S ∪ T).lcm F := dvd_lcm (mem_union_right _ hj)
  rw [mul_comm (S.lcm F)]
  apply take_lcm (dvd_mul_of_dvd_right (lcm_dvd_iff.mpr ht) _)
  intro i hi
  rw [mul_comm]
  apply take_lcm (dvd_mul_of_dvd_right (hs i hi) _)
  intro j hj
  rw [← Nat.gcd_mul_lcm]
  exact mul_dvd_mul (h i hi j hj) (Nat.lcm_dvd (hs i hi) (ht j hj))

/-- The estimate is inherited by arbitrary subsets of the interval. -/
def Within (F : ℕ → ℕ) (u v c : ℕ) : Prop :=
  ∀ S : Finset ℕ, (∀ i ∈ S, u ≤ i ∧ i < v) → S.prod F ≤ c*S.lcm F

theorem one (F : ℕ → ℕ) (u : ℕ) : Within F u (u+1) 1 := by
  intro S h
  rcases S.eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  have he : S = {x} := by
    ext y
    rw [mem_singleton]
    constructor
    · intro hy
      have := h x hx
      have := h y hy
      omega
    rintro rfl
    exact hx
  simp [he]

theorem Within.join (hs : Within F u v a) (ht : Within F v w b)
    (hp : ∀ i, 0 < F i) (hk : 0 < K)
    (hg : ∀ i j, u ≤ i → i < j → j < w → Nat.gcd (F i) (F j) ∣ K) :
    Within F u w (a*b*K) := by
  intro R hr
  let L := R.filter fun i => i < v
  let U := R.filter fun i => ¬ i < v
  have he : L ∪ U = R := by
    ext i
    by_cases h : i < v
    · simp [L,U,h]
    simp [L,U,le_of_not_gt h]
  have hd : Disjoint L U := disjoint_left.mpr fun _ hi hj =>
    (mem_filter.mp hj).2 (mem_filter.mp hi).2
  have hL {i : ℕ} (hi : i ∈ L) : u ≤ i ∧ i < v := by
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    exact ⟨(hr _ hi).1,hv⟩
  have hU {j : ℕ} (hj : j ∈ U) : v ≤ j ∧ j < w := by
    obtain ⟨hj,hv⟩ := mem_filter.mp hj
    exact ⟨le_of_not_gt hv,(hr _ hj).2⟩
  have hc : L.lcm F * U.lcm F ∣ K*R.lcm F := by
    rw [← he]
    exact cross fun i hi j hj => hg i j (hL hi).1 ((hL hi).2.trans_le (hU hj).1) (hU hj).2
  have hpos : 0 < R.lcm F :=
    Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => (hp i).ne')
  calc
    R.prod F = L.prod F * U.prod F := by rw [← prod_union hd, he]
    _ ≤ (a*L.lcm F)*(b*U.lcm F) :=
      Nat.mul_le_mul (hs L fun _ => hL) (ht U fun _ => hU)
    _ = (a*b)*(L.lcm F * U.lcm F) := by ring
    _ ≤ (a*b)*(K*R.lcm F) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos hk hpos) hc)
    _ = _ := by ring

end DecimalFixedPoint.Overlap
