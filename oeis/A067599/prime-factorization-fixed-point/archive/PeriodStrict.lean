import Repdigit

/-! # The spacing is strictly longer than the denominator -/

namespace DecimalFixedPoint.Progression

open OeisA67599 Tiles

variable {m d h : ℕ}

theorem period_strict (hd : fits m d) (hb : 10*a m < m-10) :
    (Nat.digits 10 (m-10)).length < period m := by
  have hh := (period_bounds hd).1
  obtain ⟨V,hV⟩ := order_iff.mp (dvd_refl (period m))
  have hv : (m-10)*V+1=10^period m := by
    rw [← hV,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
  have h₁ : m-10=1*(m-10) := (one_mul _).symm
  obtain ⟨j,k,_,_,hk,hk',_⟩ := period_cut hd hb hh h₁ hv
  have hV' : 10≤V := by
    by_contra! hlt
    have hz : V=9 := by omega
    rw [hz,mul_comm] at hv
    apply no_repdigit hd hb hh (show 1≤9 by decide)
    rw [one_mul]
    have := nines (period m)
    omega
  have hl := Nat.mul_le_mul_left (m-10) hV'
  have ht : m-10<10^(period m-1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=10)
    rw [← pow_succ,Nat.sub_add_cancel hh]
    omega
  have := (Nat.digits_length_le_iff (b:=10) (by decide) _).mpr ht
  omega

end DecimalFixedPoint.Progression
