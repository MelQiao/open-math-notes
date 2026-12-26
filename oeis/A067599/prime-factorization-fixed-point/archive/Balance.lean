import BalanceJoin
import BalanceGap

/-!
# Every tail of two or more equal-width singleton primes

Only the primes before the final one need descriptions. The final prime
can be arbitrary, as long as its digit length is the same.
-/

namespace DecimalFixedPoint.Balance

open OeisA67599

variable {m X q : ℕ} {l : List Block}

set_option maxHeartbeats 1000000 in
theorem bound (hl : l ≠ []) (h : Good X l) (ht : Last m X (suffix l q))
    (ha : a (m*(suffix l q).prod) = m*(suffix l q).prod) :
    X ≤ limit m (a m) l := by
  by_contra! hs
  have hm : 0 < m := lt_of_lt_of_le (by decide) ht.cofactor
  have hx := Nat.zero_lt_of_lt hs
  obtain ⟨hc,hr⟩ := h.small hm hs
  obtain ⟨he,hz⟩ := h.in_radius hx
  have hz₀ : (0:ℝ) < 1/(10*X:ℝ) := by positivity
  cases l with
  | nil => exact hl rfl
  | cons j ls =>
    let l := j::ls
    let L := (a m:ℝ)+main j
    have hu : Whole (bots l) (main j) :=
      h.head.main_whole.expand ⟨bots ls,rfl⟩
    have hu' : 0 ≤ main j := by unfold main; positivity
    have hu₁ : main j ≤ 1 := by
      have hp : (0:ℝ) < j.c := by exact_mod_cast h.head.bot
      rw [main,div_le_iff₀ hp,one_mul]
      exact_mod_cast (h.head.bounds ((h.low List.mem_cons_self).trans_lt hc)).1
    have hL : 21 ≤ L := by
      have : (21:ℝ) ≤ a m := by exact_mod_cast code_lower ht.cofactor
      exact this.trans (le_add_of_nonneg_right hu')
    obtain ⟨V,t,hV,hq,hh,hp⟩ := h.join hx hm (show 0 < L by linarith)
      ((Whole.nat _ (a m)).add hu) q
    obtain ⟨r,rs,y,ys,v,hf,hy,hv,hy'⟩ := h.second hx hV hq
    have hw := ht.width r (by rw [hf];simp)
    have hv₀ : 0 ≤ v*(1+y) := by rw [hy'];positivity
    have hv₁ : v*(1+y) ≤ 1 := by
      rw [hy',div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast (lt_shift r).le.trans_eq hw
    rw [hf] at ht ha hp
    obtain ⟨g,hg,hg',hcode⟩ := ht.normal
    rw [ha] at hcode
    let w := scale (errors X l++[t])-1
    have hsc : scale (errors X (j::ls)++[t]) = 1+w := by unfold w l;ring
    have hlin : L*w = main j*changeAt X j+(1+v*(1+y))*(1/(10*X:ℝ))+
        g*(1/(10*X:ℝ))^2 := by
      rw [hy']
      rw [← h.head.value hx] at hcode
      rw [hsc] at hp
      unfold L at hp ⊢
      linarith only [hp,hcode]
    have hbw := bound_w hL hu' hu₁ hv₀ hv₁ hg hg' hz₀ (by linarith) hlin
    have hsw := small_w hL (head_size (show size (changeAt X j::errors X ls) ≤
      radius X (j::ls) from he)) hz hbw
    have hb := end_size he hr hsw hsc
    rw [hy] at hb hsc
    obtain ⟨hpos,hupper⟩ := gap hL hz₀ hr hz hb hsc hbw hsw hv₀ hv₁ hg hg' hlin
    have hi : Whole (tops l*X) (changeAt X j) :=
      (h.head.change_whole hx).expand ⟨tops ls,by change j.a*tops ls*X = _;ring⟩
    have hi' := gap_whole hx (show L = (a m:ℝ)+main j from rfl)
      hu hv hi (h.sum_whole hx) hh
    have hsum : (errors X (j::ls)).sum+t = (changeAt X j::y::ys).sum := by
      rw [← hy,List.sum_append,List.sum_singleton]
    rw [hsum] at hi'
    exact (not_le.mpr hs) (h.recover hm hc
      (show L ≤ (a m:ℝ)+1 from add_le_add_right hu₁ _) hpos hupper hi')

#print axioms bound

end DecimalFixedPoint.Balance
