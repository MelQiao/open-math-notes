import TinyRows

/-! # Each listed residue class works, and the modulus is exact -/

namespace DecimalFixedPoint.Tiny

open OeisA67599 Progression Tri

def valid (x : Row) : Bool :=
  decide (2 ≤ x.m ∧ x.m-10 < 10^6 ∧ a x.m = x.A ∧
    10*x.A < x.m-10 ∧ x.m-10 ≤ 100*x.A ∧ 1 ≤ x.d ∧ x.d ≤ x.h) &&
  divisible (x.m-10) (10*x.A) x.d && checkOrder (x.m-10) x.h x.factors

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem rows_checked : rows.all valid = true := by decide +kernel

theorem exact_row {x : Row} (hx : x ∈ rows) :
    2 ≤ x.m ∧ x.m-10 < 10^6 ∧ a x.m = x.A ∧ 10*x.A < x.m-10 ∧ x.m-10 ≤ 100*x.A ∧
    1 ≤ x.d ∧ x.d ≤ x.h ∧ period x.m = x.h ∧ ∀ d, fits x.m d ↔ x.d ≡ d [MOD x.h] := by
  have hh := List.all_eq_true.mp rows_checked x hx
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨hm,hb,ha,hl,hu,hd,h₁⟩,h₂⟩,h₃⟩ := hh
  have hp : period x.m = x.h := order_sound h₃
  have hf : fits x.m x.d := by
    rw [fits,ha]
    exact divisible_sound h₂
  refine ⟨hm,hb,ha,hl,hu,hd,h₁,hp,fun d => ?_⟩
  rw [fits_iff hf,hp]

end DecimalFixedPoint.Tiny

