import SplitSmall

/-! # Eliminating the variable prime in the second branch of a quadratic split -/

namespace DecimalFixedPoint.Affine.Split

variable {B C r R T s t D a : ℤ}

private def gain (B a t : ℤ) :=
  10*B^5*t^3 + 100000*B^5*t + 100000000*B^4*t +
    B^3*(B-3000)*a*t^2 + a*(a*t-100*B^2)^2

private theorem gain_pos (hb : 3000<B) (ha : 0<a) (ht : 0<t) :
    0 < gain B a t := by
  have : 0<B-3000 := by omega
  have : 0<B := by omega
  unfold gain
  positivity

private theorem gain_lt (hb : 3000<B) (ha : 0<a) (ht : 0<t)
    (ha' : a ≤ B^3) (ht' : t ≤ B^3) : gain B a t < B^18 := by
  have hp : 0<B := by omega
  have hpow (m : ℕ) (h : m≤15) : B^m ≤ B^15 := pow_le_pow_right₀ (by omega) h
  have hp₁ : B^5*t^3 ≤ B^14 := by
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le ht' 3)
      (show 0≤B^5 by positivity)]
  have hp₂ : B^5*t ≤ B^8 := by
    linarith only [mul_le_mul_of_nonneg_left ht' (show 0≤B^5 by positivity)]
  have hp₃ : B^4*t ≤ B^7 := by
    linarith only [mul_le_mul_of_nonneg_left ht' (show 0≤B^4 by positivity)]
  have hp₄ : B^3*(B-3000)*a*t^2 ≤ B^13 := by
    have h₁ := mul_le_mul_of_nonneg_left (show B-3000≤B by omega) (show 0≤B^3 by positivity)
    have h₂ := mul_le_mul h₁ ha' ha.le (show 0≤B^3*B by positivity)
    linarith only [mul_le_mul h₂ (pow_le_pow_left₀ ht.le ht' 2) (sq_nonneg _)
      (show 0≤B^3*B*B^3 by positivity)]
  have hp₅ : a*(a*t-100*B^2)^2 ≤ B^15 := by
    have hi : 100*B^2 ≤ B^6 := by
      have h : 100≤B^4 := le_trans (show 100≤B^1 by rw [pow_one]; omega)
        (pow_le_pow_right₀ (by omega) (by decide))
      linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg B)]
    have hu : a*t ≤ B^6 := by
      linarith only [mul_le_mul ha' ht' ht.le (show 0≤B^3 by positivity)]
    have hs : (a*t-100*B^2)^2 ≤ B^12 := by
      have hl : 0 ≤ B^6+(a*t-100*B^2) := by linarith only [hi,mul_pos ha ht]
      have hr : 0 ≤ B^6-(a*t-100*B^2) := by linarith only [hu,sq_nonneg B]
      linarith only [mul_nonneg hl hr]
    linarith only [mul_le_mul ha' hs (sq_nonneg _) (show 0≤B^3 by positivity)]
  have hh : 100100012 * B^15 < B^18 := by
    have : 100100012 < B^3 := lt_of_lt_of_le (show (100100012:ℤ)<3000^3 by decide)
      (pow_le_pow_left₀ (by decide) hb.le 3)
    linarith only [mul_lt_mul_of_pos_right this (show 0<B^15 by positivity)]
  unfold gain
  linarith only [hp₁,hp₂,hp₃,hp₄,hp₅,hpow 14 (by decide),hpow 8 (by decide),
    hpow 7 (by decide),hpow 13 (by decide),hh]

private theorem exact_identity (B a t r R T C L c : ℤ)
    (hl : L=a*B*t-100000*B^2) (hc : c=B^2*(10000+t^2)-100*a*t)
    (h₁ : L*r-c=100000*B^2*C*R) (h₂ : a*r^2-(B*r-100)*t=10000*T) :
    gain B a t = T*L^2 - 10*B^2*C*R*(a*(L*r+c)-B*t*L) := by
  apply mul_left_cancel₀ (show (10000:ℤ)≠0 by decide)
  subst L c
  unfold gain
  linear_combination (a*B*t-100000*B^2)^2*h₂ -
    (a*((a*B*t-100000*B^2)*r+(B^2*(10000+t^2)-100*a*t))-B*t*(a*B*t-100000*B^2))*h₁

theorem large (hb : 3000<B) (hr : 0<r) (ha : 0<a) (ht : 0<t)
    (ha' : a ≤ B^3) (ht' : t ≤ B^3) (hd : B^18 ≤ D) (hdR : D ∣ R) (hdT : D ∣ T)
    (hs : r^2*s+t=(B*r+100)*T)
    (he : a*(B*r+100)=10000*s+B^2*t)
    (hf : s*t=B^2*(10*C*R+10*r+1)) : False := by
  have hB : 0<B := by omega
  let L := a*B*t-100000*B^2
  let c := B^2*(10000+t^2)-100*a*t
  have h₁ : L*r-c=100000*B^2*C*R := by
    unfold L c
    linear_combination t*he+10000*hf
  have h₂ : a*r^2-(B*r-100)*t=10000*T := by
    apply mul_left_cancel₀ (show B*r+100≠0 by positivity)
    linear_combination r^2*he+10000*hs
  have hv : D ∣ gain B a t := by
    rw [exact_identity B a t r R T C L c rfl rfl h₁ h₂]
    exact dvd_sub (dvd_mul_of_dvd_left hdT _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdR _) _)
  exact (not_le_of_gt ((gain_lt hb ha ht ha' ht').trans_le hd))
    (Int.le_of_dvd (gain_pos hb ha ht) hv)

end DecimalFixedPoint.Affine.Split
