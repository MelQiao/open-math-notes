import QuadEnd
import TileTriple
import Uniform

/-! # All full repetitions of words of at most four decimal digits -/

namespace DecimalFixedPoint.Tiles

open OeisA67599 DecimalFixedPoint.Affine

variable {n W f b : ℕ}

theorem no_four (hn : 2 ≤ n) (ha : a n=n) (hw : 1000≤W)
    (hw' : W<10000) : n≠W*series 4 b := by
  intro he
  have hb : 4≤b := by
    have hl := fifteen_digits hn ha
    have hs : n<10^(4*b) := by rw [he]; exact repeated_lt hw' b
    by_contra! hh
    exact (not_lt_of_ge hl) (hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  exact Quads.impossible (n:=n) (W:=W) (b:=b) ⟨hn,ha,hw,hw',hb,he⟩

theorem no_period_le_four (hn : 2 ≤ n) (ha : a n=n)
    (hf : 1≤f) (hf' : f≤4) (hb : 2≤b) (hw : 10^(f-1)≤W) (hw' : W<10^f) :
    n≠copies 0 W f b := by
  rcases show f≤3 ∨ f=4 by omega with h|rfl
  · exact no_period_le_three hn ha hf h hb hw hw'
  rw [value]
  exact no_four hn ha hw hw'

end DecimalFixedPoint.Tiles
