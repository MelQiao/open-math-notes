import TileResidues
import OnesResult
import Powerful

/-! # No fixed point is made by repeating a word of one or two digits -/

namespace DecimalFixedPoint.Tiles

open OeisA67599 DecimalFixedPoint.Affine

variable {n W f b h : ℕ}

theorem not_all_ones (hn : 2 ≤ n) (ha : a n=n) : 9*n+1 ≠ 10^h := by
  intro he
  obtain ⟨q,hq,hmax⟩ := n.primeFactors.exists_max_image id (by
    obtain ⟨p,hp,_⟩ := singleton hn ha
    exact ⟨p,hp⟩)
  have hc := few_ones hn ha he
  exact Ones.no_repunit hn ha (by omega) hq hmax
    (ones_entry hn ha (Nat.prime_of_mem_primeFactors hq).pos (prime_entry hq) he)

theorem value (W f b : ℕ) : copies 0 W f b = W*series f b := by
  induction b with
  | zero => simp [copies,series]
  | succ b ih => rw [copies,series,ih,mul_add W,mul_one,mul_assoc]

theorem no_short_period (hn : 2 ≤ n) (ha : a n=n)
    (hf : f=1 ∨ f=2) (hb : 2 ≤ b) (hw : 10^(f-1) ≤ W) (hw' : W < 10^f) :
    n ≠ copies 0 W f b := by
  rw [value]
  intro he
  obtain ⟨p,hp,hp'⟩ := singleton hn ha
  have hm := one_entry hp hp'
  rcases hf with rfl|rfl
  · have hW := digit_one hn ha hm hw hw' he
    rw [hW,one_mul] at he
    exact not_all_ones hn ha (h:=b) (by rw [he,nines])
  obtain ⟨x,hx,hW⟩ := form hn ha hm hw hw' he
  by_cases h₁ : x=1
  · have h₁₁ : W = series 1 2 := by
      rw [show series 1 2=11 by decide]
      omega
    rw [h₁₁,← combine] at he
    exact not_all_ones hn ha (h:=2*b) (by rw [he,nines])
  have h {z : ℕ} (hz : z.Prime) (hd : z ∣ n) : Compatible x z :=
    matches_word hn ha hw hw' he hx hW hz hd
  have hv := remaining (fun p hp hd => h hp (hd.trans (by rw [he]; exact dvd_mul_right _ _)))
    hw hx hW h₁
  exact impossible hv hb (fun p hp hd =>
    h hp (hd.trans (by rw [he]; exact dvd_mul_left _ _)))

end DecimalFixedPoint.Tiles
