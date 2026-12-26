import SplitParameter
import NormWheel

/-! # Putting every square of the prefix into one of the roots -/

namespace DecimalFixedPoint.NormWheel

open DecimalFixedPoint.Affine

variable {M A T x y a b c z j : ℕ}

private theorem small_product (ha : 0 < a) (hc : 0 < c)
    (hl : 100*(a*b)<M) (he : c*(M+100)=10000*a+b) :
    b*c ≤ 100 := by
  have h₁ : M+100 ≤ 10000*a+b := he ▸ Nat.le_mul_of_pos_left _ hc
  have h₂ : b ≤ 100 := by
    by_contra! h
    nlinarith only [h₁,hl,h,show 1≤a from ha]
  apply Nat.le_of_mul_le_mul_right _ (show 0<M+100 by omega)
  rw [mul_assoc,he]
  nlinarith only [h₂,hl]

theorem norm_equation (hm : 2200<M) (ha : 0 < a) (hb : 0 < b)
    (hl : 100*(a*b)<M) (hs : M^2*a+b=10^j*(M+100)) :
    3 ≤ j ∧ ∃ c : ℕ, 0 < c ∧ b*c ≤ 100 ∧ c*M^2+100*b=b*M+10^(j+4) := by
  have ht : 100 < 10^j := by
    apply Nat.lt_of_mul_lt_mul_right (a:=M+100)
    rw [← hs]
    nlinarith only [hm,Nat.le_mul_of_pos_right (M^2) ha,hb]
  have h₁ : (10^j+100*a)*(M+100)=M*a*(M+100)+(10000*a+b) := by
    linear_combination -hs
  have h₂ : M*a < 10^j+100*a := by
    apply Nat.lt_of_mul_lt_mul_right (a:=M+100)
    rw [h₁]
    omega
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le h₂.le
  have he : c*(M+100)=10000*a+b := by
    rw [hc,add_mul] at h₁
    exact Nat.add_left_cancel h₁
  refine ⟨?_,c,by omega,small_product ha (by omega) hl he,?_⟩
  · have h' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
      (show 10^2 < 10^j from ht)
    omega
  rw [pow_add]
  linear_combination M*he - 100*he - 10000*hc

theorem norm_match (hm : 2200<M) (hg : Good M) (hc : 0 < c) (hbc : b*c ≤ 100)
    (he : c*M^2+100*b=b*M+10^(j+4)) :
    b.gcd 100 = c.gcd 100 ∧ Matches b c (j+2) (2*c*M-b) := by
  constructor
  · have h₁ : 100*b ≡ 0 [MOD 100] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have h₂ : 10^(j+4) ≡ 0 [MOD 100] := Nat.modEq_zero_iff_dvd.mpr (by
      rw [pow_add]; exact dvd_mul_of_dvd_right (by decide) _)
    have h₃ := (h₁.symm.add_left (c*M^2)).trans (he.symm ▸ h₂.add_left (b*M))
    rw [add_zero,add_zero] at h₃
    have hco : M.Coprime 100 := hg.unit_ten.pow_right 2
    rw [Nat.gcd_comm b,Nat.gcd_comm c]
    have h := h₃.gcd_eq
    rw [Nat.gcd_comm (c*M^2),Nat.gcd_comm (b*M),
        (hco.pow_left 2).gcd_mul_right_cancel_right c,hco.gcd_mul_right_cancel_right b] at h
    exact h.symm
  have h' : b ≤ 2*c*M := by
    have := Nat.le_mul_of_pos_right b hc
    have := Nat.le_mul_of_pos_left M (show 0<2*c by omega)
    omega
  unfold Matches
  rw [show j+2+2=j+4 by omega]
  zify [h'] at *
  linear_combination 4*(c:ℤ)*he

end DecimalFixedPoint.NormWheel
