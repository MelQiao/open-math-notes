import ShortCost

/-! # Two digits of separation beyond the width of m−10 -/

namespace DecimalFixedPoint.Progression

open OeisA67599

variable {m d h t : ℕ}

theorem multiple_large (hd : fits m d) (hb : 10*a m < m-10)
    (hh : 0 < h) (hm : period m ∣ h) :
    (m-10)*100 < 10^h := by
  obtain ⟨V,hV⟩ := order_iff.mp hm
  have hv : (m-10)*V+1=10^h := by
    rw [← hV,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
  by_contra! ht
  have hl : V < 100 := by
    by_contra! hh'
    have := Nat.mul_le_mul_left (m-10) hh'
    omega
  obtain ⟨w,k,t,H⟩ := ShortPeriod.make hd hb hh hv hl
  exact H.impossible

theorem period_plus (hd : fits m d) (hb : 10*a m < m-10) :
    (Nat.digits 10 (m-10)).length+2 ≤ period m := by
  have hh := (period_bounds hd).1
  have ht := multiple_large hd hb hh (dvd_refl _)
  have hm : 2 ≤ m := by omega
  have := Balance.code_lower hm
  have h₂ : 2 ≤ period m := by
    by_contra! hz
    have := Nat.pow_le_pow_right (by decide : 0 < 10) (show period m ≤ 1 by omega)
    omega
  have hl : m-10 < 10^(period m-2) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=100)
    rw [show 100=10^2 from rfl,← pow_add,Nat.sub_add_cancel h₂]
    exact ht
  have := (Nat.digits_length_le_iff (b:=10) (by decide) _).mpr hl
  omega

theorem two_lengths (hd : fits m d) (ht : fits m t) (hb : 10*a m < m-10) (hl : d < t) :
    d+(Nat.digits 10 (m-10)).length+2 ≤ t := by
  have hh := (Nat.modEq_iff_dvd' hl.le).mp ((fits_iff hd).mp ht)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hh
  have := period_plus hd hb
  omega

end DecimalFixedPoint.Progression
