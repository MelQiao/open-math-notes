import GcdCheck
import TriFamilies

/-! # Exactly which of the 713 progressions have a nontrivial common divisor? -/

namespace DecimalFixedPoint.Tri

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 3000000

theorem checked_neighbors :
    (catalogue.live.all fun x => Neighbors.test x.c (x.m-10) x.d x.h) = true := by
  decide +kernel

#print axioms checked_neighbors


theorem adjacent {x : Family} (hx : x ∈ catalogue.live) (i : ℕ) :
    Nat.Coprime (x.term i) (x.term (i+1)) := by
  have ht := List.all_eq_true.mp checked_neighbors x hx
  have hc := (Tree.feasible verified hx).1
  have hh : 10^x.h ≡ 1 [MOD x.m-10] := by
    rw [← ZMod.natCast_eq_natCast_iff,← hc.period]
    simp
  exact Neighbors.periodic (by have := hc.lo; omega) ht hc.fits hh i

/-- The filter is exact for obstructions by a fixed common divisor. -/
theorem uniform_iff {w : Record} (hw : w ∈ catalogue.rows) :
    w.f ≠ 0 ↔ ∃ f, 1 < f ∧ ∀ i, f ∣ w.x.term i := by
  constructor
  · intro hf
    exact ⟨w.f,(constant_factor hw hf 0).1,fun i => (constant_factor hw hf i).2.2.1⟩
  · rintro ⟨f,hl,hd⟩ hz
    have hc := adjacent (x := w.x) (Tree.live_iff.mpr ⟨w,hw,hz,rfl⟩) 0
    have h := Nat.dvd_gcd (hd 0) (hd (0+1))
    rw [Nat.coprime_iff_gcd_eq_one.mp hc,Nat.dvd_one] at h
    omega

end DecimalFixedPoint.Tri
