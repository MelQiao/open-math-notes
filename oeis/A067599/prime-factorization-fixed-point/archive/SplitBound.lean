import SplitLarge

/-! # No quadratic split when the newest prime is large -/

namespace DecimalFixedPoint.Affine.Split

variable {B C r R T s t D a δ : ℤ}

private theorem big_power (hb : 3000 < B) (hr : B^20 ≤ r) (hs : 0 < s) (ht : 0 < t)
    (hsum : r^2*s+t=(B*r+100)*T) : B^18 ≤ T := by
  have hB : 0<B := by omega
  have hr' : 0<r := lt_of_lt_of_le (by positivity) hr
  have hbr : 100<B*r := lt_of_lt_of_le (show 100<B*1 by omega)
    (mul_le_mul_of_nonneg_left (show 1≤r by omega) hB.le)
  have hh : 2*B^19 ≤ r := by
    apply le_trans _ hr
    linarith only [mul_le_mul_of_nonneg_right (show 2≤B by omega) (show 0≤B^19 by positivity)]
  apply le_of_mul_le_mul_left _ (show 0<B*r+100 by positivity)
  linarith only [mul_le_mul_of_nonneg_right hh hr'.le,hsum,
    mul_le_mul_of_nonneg_left (show 1 ≤ s by omega) (sq_nonneg r),
    mul_lt_mul_of_pos_right hbr (show 0<B^18 by positivity),ht]

private theorem coeff (hb : 3000 < B) (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (hp : 100*(s*t)<B^3*r)
    (he : a*(B*r+100)=10000*s+B^2*t) (ha : 0<a) (hbig : B^4<s) :
    a ≤ B^3 ∧ t ≤ B^3 := by
  have hB : 0<B := by omega
  have h₀ : 100*B^2*t < B*r := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg B)
    linarith only [mul_lt_mul_of_pos_right hbig ht,hp]
  have h₁ : 100*s < B^3*r := by
    linarith only [hp,mul_le_mul_of_nonneg_left (show 1≤t by omega) hs.le]
  have h₂ : a ≤ 101*B^2 := by
    apply le_of_mul_le_mul_right _ (show 0<B*r+100 by positivity)
    have h₃ : B*r ≤ B^3*r := by
      apply mul_le_mul_of_nonneg_right _ hr.le
      simpa using (pow_le_pow_right₀ (a:=B) (by omega) (show 1≤3 by decide))
    linarith only [he,h₀,h₁,h₃,show 0<B*r by positivity,sq_nonneg B]
  have h₄ : B*r < 20000*s := by
    linarith only [he,h₀,hs,mul_le_mul_of_nonneg_right (show 1 ≤ a by omega)
      (show 0≤B*r+100 by positivity)]
  have h₅ : t ≤ 200*B^2 := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [hp,mul_lt_mul_of_pos_left h₄ (sq_pos_of_pos hB)]
  have h₆ : 200*B^2 ≤ B^3 := by
    linarith only [mul_le_mul_of_nonneg_right (show 200≤B by omega) (sq_nonneg B)]
  constructor <;> linarith only [h₂,h₅,h₆,sq_nonneg B]

theorem limit (hb : 3000<B) (hc : 0<C) (hr : 0<r) (hR : r<R)
    (hT : 0<T) (hs : 0<s) (ht : 0<t) (hD : D=min R T) (hdR : D ∣ R) (hdT : D ∣ T)
    (hsum : r^2*s+t=(B*r+100)*T) (hprod : s*t=B^2*(10*C*R+10*r+1))
    (hsize : 100*(10*C*R+10*r+1)<B*r) : r < B^20 := by
  by_contra! hbig
  have hB : 0<B := by omega
  have hD' : B^18 ≤ D := by
    rw [hD]
    exact le_min ((pow_le_pow_right₀ (by omega) (show 18≤20 by decide)).trans
      (hbig.trans hR.le)) (big_power hb hbig hs ht hsum)
  let δ := r*s-B*T
  let a := 100*s-B*δ
  have he : r*s=B*T+δ := by unfold δ; ring
  have hf : δ*r+t=100*T := by
    unfold δ
    linear_combination hsum
  have hg : a*(B*r+100)=10000*s+B^2*t := by
    unfold a δ
    linear_combination -B^2*hsum
  have ha : 0<a := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (show 0≤B*r+100 by positivity)
    have hh : 0<10000*s+B^2*t := by positivity
    omega
  have hp : 100*(s*t)<B^3*r := by
    rw [hprod]
    linarith only [mul_lt_mul_of_pos_left hsize (sq_pos_of_pos hB)]
  rcases le_or_gt s (B^4) with h|h
  · have hl : -B^4 ≤ δ := by
      apply le_of_mul_le_mul_right _ hr
      have hx : B^3*r ≤ B^4*r :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by omega) (by decide)) hr.le
      linarith only [hf,hT,hx,hp,mul_le_mul_of_nonneg_right (show 1 ≤ s by omega) ht.le,ht]
    have hu : δ ≤ B^4 := by
      apply le_of_mul_le_mul_left _ hB
      unfold a at ha
      linarith only [ha,h,mul_le_mul_of_nonneg_right (show 100≤B by omega)
        (show 0≤B^4 by positivity)]
    exact small (by omega) hc hs h ⟨hl,hu⟩ (by omega) hT
      ((pow_le_pow_right₀ (by omega) (show 14≤18 by decide)).trans hD') hdR hdT he hf hprod
  obtain ⟨ha',ht'⟩ := coeff hb hr hs ht hp hg ha h
  exact large hb hr ha ht ha' ht' hD' hdR hdT hsum hg hprod

end DecimalFixedPoint.Affine.Split
