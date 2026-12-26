import QuadRead

/-! # Incompatible pairs of prime factors in a four-digit word -/

namespace DecimalFixedPoint.Quads
open Tiles
variable {n W b r p d : ℕ}

def forbidden := [3,4,5,7,11,13,23,29,41]

private def valid (W : ℕ) : Bool :=
  !((fits W 9901 && fits W 3) ||
    (fits W 137 && fits W 17) ||
    (fits W 271 && fits W 41) ||
    (fits W 239 && fits W 29) ||
    (fits W 4093 && fits W 11) ||
    (fits W 521 && fits W 53) ||
    (fits W 139 && fits W 47) ||
    (fits W 349 && fits W 59) ||
    (fits W 1231 && fits W 83))

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem checked : (List.range 10000).all valid := by decide +kernel

private theorem proved (p : ℕ) (h : 2 ≤ p)
    (hg : Nat.gcd p (Nat.factorial (Nat.sqrt p))=1) : p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h,fun m hm hs hd => ?_⟩
  have hc : p.Coprime (Nat.sqrt p).factorial := hg
  have := (Nat.Coprime.of_dvd_left hd hc).eq_one_of_dvd (Nat.dvd_factorial (by omega) hs)
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem Pattern.avoid_count (h : Pattern n W b) (hr : r ∈ forbidden) : ¬r ∣ b := by
  intro hd
  have hx := List.all_eq_true.mp checked W (List.mem_range.mpr h.hw')
  simp only [valid,Bool.not_eq_true',Bool.or_eq_false_iff] at hx
  simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h₁ := h.sub hd (proved 9901 (by decide) (by decide +kernel)) (by decide)
    have h₂ := h.sub hd (proved 3 (by decide) (by decide +kernel)) (by decide)
    simp [h₁,h₂] at hx
  · have h₁ := h.sub hd (proved 137 (by decide) (by decide +kernel)) (by decide)
    have h₂ := h.sub hd (proved 17 (by decide) (by decide +kernel)) (by decide)
    simp [h₁,h₂] at hx
  · have h₁ := h.sub hd (proved 271 (by decide) (by decide +kernel)) (by decide)
    have h₂ := h.sub hd (proved 41 (by decide) (by decide +kernel)) (by decide)
    simp [h₁,h₂] at hx
  · have h₁ := h.sub hd (proved 239 (by decide) (by decide +kernel)) (by decide)
    have h₂ := h.sub hd (proved 29 (by decide) (by decide +kernel)) (by decide)
    simp [h₁,h₂] at hx
  · have h₁ := h.sub hd (proved 4093 (by decide) (by decide +kernel)) (by decide)
    have h₂ := h.sub hd (proved 11 (by decide) (by decide +kernel)) (by decide)
    simp [h₁,h₂] at hx
  · have h₁ := h.sub hd (proved 521 (by decide) (by decide +kernel)) (by decide)
    have h₂ := h.sub hd (proved 53 (by decide) (by decide +kernel)) (by decide)
    simp [h₁,h₂] at hx
  · have h₁ := h.sub hd (proved 139 (by decide) (by decide +kernel)) (by decide)
    have h₂ := h.sub hd (proved 47 (by decide) (by decide +kernel)) (by decide)
    simp [h₁,h₂] at hx
  · have h₁ := h.sub hd (proved 349 (by decide) (by decide +kernel)) (by decide)
    have h₂ := h.sub hd (proved 59 (by decide) (by decide +kernel)) (by decide)
    simp [h₁,h₂] at hx
  · have h₁ := h.sub hd (proved 1231 (by decide) (by decide +kernel)) (by decide)
    have h₂ := h.sub hd (proved 83 (by decide) (by decide +kernel)) (by decide)
    simp [h₁,h₂] at hx

theorem Pattern.part (h : Pattern n W b) :
    ∃ c : ℕ, c ∣ b ∧ 5≤c ∧ Odd c := by
  have h₄ := h.avoid_count (by decide : 4 ∈ forbidden)
  have h₃ := h.avoid_count (by decide : 3 ∈ forbidden)
  have hb := h.hb
  by_cases he : 2 ∣ b
  · refine ⟨b/2,Nat.div_dvd_of_dvd he,by omega,?_⟩
    rw [Nat.odd_iff]
    omega
  exact ⟨b,dvd_refl _,by omega,Nat.odd_iff.mpr (by omega)⟩

end DecimalFixedPoint.Quads
