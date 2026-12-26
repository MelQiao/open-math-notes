import QuadraticSplit

/-! # Reducing the quadratic neighbor to powers of a fixed quotient -/

namespace DecimalFixedPoint.DecimalLift

variable {d B t q : ℤ} {h f : ℕ} {z y β γ : Zsqrtd d}

private theorem norm_one_square (hd : d ≤ -2) (he : z.norm=1) : z^2=1 := by
  rw [Zsqrtd.norm_def] at he
  have h₁ : z.im = 0 := by
    by_contra hu
    have hi : 1 ≤ z.im*z.im := by
      have := mul_self_pos.mpr hu
      omega
    have h₂ := mul_le_mul_of_nonpos_left hi (show d ≤ 0 by omega)
    rw [mul_one,← mul_assoc] at h₂
    have := mul_self_nonneg z.re
    omega
  rw [h₁,mul_zero,sub_zero] at he
  rw [sq]
  apply Zsqrtd.ext <;>
    simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_one,Zsqrtd.im_one,h₁,he] <;> ring

private theorem same_square (hd : d ≤ -2) (he : z.norm=y.norm)
    (hz : z.norm ≠ 0) (h : z ∣ y) : y^2=z^2 := by
  obtain ⟨w,rfl⟩ := h
  rw [Zsqrtd.norm_mul] at he
  have hw : w.norm = 1 := mul_left_cancel₀ hz (he.symm.trans (mul_one _).symm)
  rw [mul_pow,norm_one_square hd hw,mul_one]

theorem quotient_norm (hb : B ≠ 0) (hn : β.norm=B^h)
    (ht : 1-d*t^2=B*q) (he : alpha d t^h=β*γ) : γ.norm=q^h := by
  have hu := congrArg Zsqrtd.norm he
  rw [norm_power,alpha_norm,ht,mul_pow,Zsqrtd.norm_mul,hn] at hu
  exact mul_left_cancel₀ (pow_ne_zero _ hb) hu.symm

private theorem power_divisor (hd : d ≤ -2)
    (hn : z.norm=q^f) (hq : q ≠ 0) (hb : β.norm=B^h) (hg : γ.norm=q^h)
    (hc : IsCoprime q B) (he : alpha d t^h=β*γ)
    (hz : z ∣ alpha d t^f) : (z-1).norm ∣ (γ^(20*f)-1).norm := by
  have h₁ := pow_dvd_pow_of_dvd hz h
  rw [← pow_mul,mul_comm f h,pow_mul,he,mul_pow] at h₁
  have h₂ : z^h ∣ γ^f := by
    have hu := norm_coprime (z := z) (y := β) (by rw [hn,hb];exact hc.pow)
    exact hu.pow.dvd_of_dvd_mul_left h₁
  have h₃ : (z^h).norm=(γ^f).norm := by
    rw [norm_power,norm_power,hn,hg,← pow_mul,← pow_mul,mul_comm]
  have h₄ := same_square hd h₃
    (by rw [norm_power,hn]; exact pow_ne_zero _ (pow_ne_zero _ hq)) h₂
  have hu : γ^(20*f) = z^(h*20) := by
    rw [mul_comm 20,pow_mul,pow_mul,show 20=2*10 from rfl,pow_mul (γ^f),
      pow_mul (z^h),h₄]
  have hv : z-1 ∣ γ^(20*f)-1 := by
    rw [hu,← geom_sum_mul]
    exact dvd_mul_of_dvd_right (dvd_refl _) _
  obtain ⟨w,hw⟩ := hv
  rw [hw,Zsqrtd.norm_mul]
  exact dvd_mul_right _ _

theorem norm_neighbor (hd : d ≤ -2) (hp : Prime q) (hf : f ≠ 0)
    (ht : 1-d*t^2=B*q) (hn : z.norm=q^f) (hy : ¬q ∣ z.im)
    (hh : B ≠ 0) (hb : β.norm=B^h) (hc : IsCoprime q B)
    (he : alpha d t^h=β*γ) : (z-1).norm ∣ (γ^(20*f)-1).norm := by
  have hg := quotient_norm hh hb ht he
  rcases prime_split hp hf (ht.symm ▸ dvd_mul_left _ _) hn hy with hu|hu
  · exact power_divisor hd hn hp.ne_zero hb hg hc he hu
  · rcases z with ⟨x,y⟩
    rw [Zsqrtd.star_mk] at hu
    have h₁ : (Zsqrtd.mk x (-y) : Zsqrtd d).norm=q^f := by
      rw [Zsqrtd.norm_def] at hn ⊢
      change x*x-d*y*y=_ at hn
      change x*x-d*(-y)*(-y)=_
      linear_combination hn
    have hh' : (Zsqrtd.mk x y - 1 : Zsqrtd d).norm =
        (Zsqrtd.mk x (-y) - 1 : Zsqrtd d).norm := by
      simp only [Zsqrtd.norm_def,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_one,Zsqrtd.im_one]
      ring
    rw [hh']
    exact power_divisor hd h₁ hp.ne_zero hb hg hc he hu

#print axioms norm_neighbor

end DecimalFixedPoint.DecimalLift
