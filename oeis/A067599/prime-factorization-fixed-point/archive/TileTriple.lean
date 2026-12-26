import CycleResidues
import TileResult

/-! # All periods of at most three digits -/

namespace DecimalFixedPoint.Tiles

open OeisA67599 DecimalFixedPoint.Affine

variable {n W f b : ℕ}

theorem no_three (hn : 2 ≤ n) (ha : a n=n) (hb : 2≤b)
    (hw : 100≤W) (hw' : W<1000) : n≠W*series 3 b := by
  obtain ⟨p,hp,he⟩ := singleton hn ha
  exact fun h => Triples.impossible (n:=n) (W:=W) (b:=b)
    ⟨hn,ha,hw,hw',hb,h,one_entry hp he⟩

theorem no_period_le_three (hn : 2 ≤ n) (ha : a n=n)
    (hf : 1≤f) (hf' : f≤3) (hb : 2≤b) (hw : 10^(f-1)≤W) (hw' : W<10^f) :
    n≠copies 0 W f b := by
  rcases show (f=1 ∨ f=2) ∨ f=3 by omega with h|rfl
  · exact no_short_period hn ha h hb hw hw'
  rw [value]
  exact no_three hn ha hb hw hw'

end DecimalFixedPoint.Tiles
