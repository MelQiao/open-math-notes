import CycleRead

/-! # Divisors of the repeat count forced by small prime factors -/

namespace DecimalFixedPoint.Triples
open Tiles

variable {n W b d r p : ℕ}

def forbidden := [2,3,5,7,11,13,37,41]

private def valid (W : ℕ) : Bool :=
  !((fits W 7 && fits W 11 && fits W 13) || fits W 333667 ||
    (fits W 31 && fits W 41 && fits W 271) || fits W 1933 ||
    fits W 21649 || (fits W 53 && fits W 79) || fits W 2028119 ||
    (fits W 83 && fits W 1231))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem checked : (List.range 1000).all valid := by decide +kernel

private theorem proved (p : ℕ) (h : 2 ≤ p)
    (hg : Nat.gcd p (Nat.factorial (Nat.sqrt p))=1) : p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h,fun m hm hs hd => ?_⟩
  have hc : p.Coprime (Nat.sqrt p).factorial := hg
  have := (Nat.Coprime.of_dvd_left hd hc).eq_one_of_dvd (Nat.dvd_factorial (by omega) hs)
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem Pattern.coprime (h : Pattern n W b) (hr : r ∈ forbidden) : b.Coprime r := by
  have hp : r.Prime := by
    simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hx := List.all_eq_true.mp checked W (List.mem_range.mpr h.hw')
  simp only [valid,Bool.not_eq_true',Bool.or_eq_false_iff] at hx
  simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h₁ := h.sub hd (by decide +kernel : Nat.Prime 7) (by decide)
    have h₂ := h.sub hd (by decide +kernel : Nat.Prime 11) (by decide)
    have h₃ := h.sub hd (by decide +kernel : Nat.Prime 13) (by decide)
    simp [h₁,h₂,h₃] at hx
  · have h₁ := h.sub hd (proved 333667 (by decide) (by decide +kernel)) (by decide)
    simp [h₁] at hx
  · have h₁ := h.sub hd (by decide +kernel : Nat.Prime 31) (by decide)
    have h₂ := h.sub hd (by decide +kernel : Nat.Prime 41) (by decide)
    have h₃ := h.sub hd (by decide +kernel : Nat.Prime 271) (by decide)
    simp [h₁,h₂,h₃] at hx
  · have h₁ := h.sub hd (proved 1933 (by decide) (by decide +kernel)) (by decide)
    simp [h₁] at hx
  · have h₁ := h.sub hd (proved 21649 (by decide) (by decide +kernel)) (by decide)
    simp [h₁] at hx
  · have h₁ := h.sub hd (by decide +kernel : Nat.Prime 53) (by decide)
    have h₂ := h.sub hd (by decide +kernel : Nat.Prime 79) (by decide)
    simp [h₁,h₂] at hx
  · have h₁ := h.sub hd (proved 2028119 (by decide) (by decide +kernel)) (by decide)
    simp [h₁] at hx
  have h₁ := h.sub hd (by decide +kernel : Nat.Prime 83) (by decide)
  have h₂ := h.sub hd (proved 1231 (by decide) (by decide +kernel)) (by decide)
  simp [h₁,h₂] at hx

theorem Pattern.avoid (h : Pattern n W b) (hr : r ∈ forbidden)
    (h₁ : p ∣ series 3 (d*r)) (h₂ : ¬p ∣ series 3 d) : ¬p ∣ series 3 b := by
  intro hp
  have hc := Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left b (d*r)) (h.coprime hr)
  have hd := hc.dvd_of_dvd_mul_right (Nat.gcd_dvd_right b (d*r))
  have hg := Nat.dvd_gcd hp h₁
  rw [strong_series (by decide)] at hg
  exact h₂ (hg.trans (subseries (by decide) hd))

end DecimalFixedPoint.Triples
