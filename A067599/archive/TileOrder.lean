import RotationLength
import TileResult

/-! # The size of every prime factor in a full repetition -/

namespace DecimalFixedPoint.Tiles
open OeisA67599 DecimalFixedPoint.Affine

variable {n W p f b h : ℕ}

theorem rotation_length (hn : 2≤n) (ha : a n=n) (hf : 0 < f)
    (hw : 10^(f-1)≤W) (hw' : W<10^f) (he : n=copies 0 W f b)
    (hp : p.Prime) (hd : p ∣ n) (hl : 10^f≤p)
    (hh : 0 < h) (ht : 10^h ≡ 1 [MOD p]) :
    (Nat.digits 10 p).length^2 ≤ 2*f*h := by
  rw [value] at he
  exact width_at_order hn ha hf hh (fun _ => not_all_ones hn ha) hw hw' he hp hd hl ht

theorem all_lengths (hn : 2≤n) (ha : a n=n) (hf : 0 < f) (hb : 0 < b)
    (hw : 10^(f-1)≤W) (hw' : W<10^f) (he : n=copies 0 W f b)
    (hp : p.Prime) (hd : p ∣ n) :
    (Nat.digits 10 p).length^2 ≤ 2*f*(f*b) := by
  rcases lt_or_ge p (10^f) with h|h
  · have hl := (Nat.digits_length_le_iff (b:=10) (by decide) p).mpr h
    rw [pow_two]
    exact Nat.mul_le_mul (hl.trans (by omega)) (hl.trans (Nat.le_mul_of_pos_right f hb))
  apply rotation_length hn ha hf hw hw' he hp hd h (Nat.mul_pos hf hb)
  rw [value] at he
  rw [he] at hd
  have hs := (hp.dvd_mul.mp hd).resolve_left (fun hd =>
    (not_le_of_gt (hw'.trans_le h)) (Nat.le_of_dvd ((Nat.one_le_pow (f-1) 10 (by decide)).trans hw) hd))
  rw [← series_eq f b]
  simpa only [zero_add] using
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hs (10^f-1))).add_right 1

end DecimalFixedPoint.Tiles
