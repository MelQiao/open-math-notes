import LocalSplit

/-! # The smaller factor after removing a prime square -/

namespace DecimalFixedPoint.Affine.Split

variable {B C r R T s t D δ : ℤ}

theorem vanish (h : D ∣ s) (h₁ : -D < s) (h₂ : s < D) : s=0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)

private theorem signs (hb : 1000<B) (hs : 0<s)
    (he : s*δ^2+10*B^2*δ+s*B^2=0) :
    100*s^2-B*δ*s-10*B^3<0 := by
  have hB : 0<B := by omega
  have hn : δ<0 := by
    by_contra! h
    exact (ne_of_gt (by positivity)) he
  have hl : 0 < s*δ+10*B^2 := by
    by_contra! h
    have h' := mul_nonneg_of_nonpos_of_nonpos h hn.le
    have hp : 0<s*B^2 := by positivity
    linarith only [he,h',hp]
  have hu : 0<B^3+100*s*δ := by
    linarith only [mul_pos (show 0<B-1000 by omega) (sq_pos_of_pos hB),hl]
  by_contra! h
  have hi := mul_nonpos_of_nonpos_of_nonneg hn.le h
  linarith only [hi,mul_pos hs hu,congrArg (B * ·) he]

private theorem under (hb : 1000<B) (hs : 0<s) (hs' : s ≤ B^4)
    (hδ : -B^4 ≤ δ ∧ δ ≤ B^4) :
    -(B^14) < s*δ^2+10*B^2*δ+s*B^2 ∧
    s*δ^2+10*B^2*δ+s*B^2 < B^14 := by
  have hB : 0<B := by omega
  have hd : δ^2 ≤ B^8 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hδ.2)
      (show 0 ≤ B^4+δ by linarith only [hδ.1])]
  have ha : s*δ^2 ≤ B^12 := by
    rw [show (12:ℕ)=4+8 by decide,pow_add]
    exact mul_le_mul hs' hd (sq_nonneg _) (by positivity)
  have hc : s*B^2 ≤ B^6 := by
    linarith only [mul_le_mul_of_nonneg_right hs' (sq_nonneg B)]
  have he : B^6 ≤ B^12 := pow_le_pow_right₀ (by omega) (by decide)
  have hf : 12*B^12 < B^14 := by
    linarith only [mul_lt_mul_of_pos_right (show 12<B^2 by nlinarith) (show 0<B^12 by positivity)]
  constructor
  · linarith only [hf,he,show 0<B^6 by positivity,mul_nonneg hs.le (sq_nonneg δ),mul_nonneg hs.le (sq_nonneg B),
      mul_le_mul_of_nonneg_left hδ.1 (sq_nonneg B)]
  linarith only [ha,hc,hf,he,mul_le_mul_of_nonneg_left hδ.2 (sq_nonneg B)]

theorem small (hb : 1000<B) (hc : 0<C) (hs : 0<s) (hs' : s ≤ B^4)
    (hδ : -B^4 ≤ δ ∧ δ ≤ B^4)
    (hR : 0<R) (hT : 0<T) (hd : B^14 ≤ D) (hdR : D ∣ R) (hdT : D ∣ T)
    (he : r*s=B*T+δ) (hf : δ*r+t=100*T)
    (hg : s*t=B^2*(10*C*R+10*r+1)) : False := by
  have hB : 0<B := by omega
  have hi : s*δ^2+10*B^2*δ+s*B^2 =
      (100*s^2-B*δ*s-10*B^3)*T-10*B^2*s*C*R := by
    linear_combination s^2*hf-s*hg-(s*δ+10*B^2)*he
  have hu := under hb hs hs' hδ
  have hv := vanish (D:=D) (s:=s*δ^2+10*B^2*δ+s*B^2)
    (by rw [hi]; exact dvd_sub (dvd_mul_of_dvd_right hdT _) (dvd_mul_of_dvd_right hdR _))
    (by omega) (by omega)
  have ht := mul_neg_of_neg_of_pos (signs hb hs hv) hT
  have hr : 0<10*B^2*s*C*R := by positivity
  omega

end DecimalFixedPoint.Affine.Split
