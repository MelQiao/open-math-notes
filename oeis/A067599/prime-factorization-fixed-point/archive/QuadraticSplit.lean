import DecimalFields
import Mathlib.RingTheory.Coprime.Lemmas

/-! # An elementary factorization in the ring of quadratic integers -/

namespace DecimalFixedPoint.DecimalLift

variable {d B t q : ℤ} {h f : ℕ} {z y : Zsqrtd d}

def alpha (d t : ℤ) : Zsqrtd d := ⟨1,t⟩

theorem alpha_norm (d t : ℤ) : (alpha d t).norm = 1-d*t^2 := by
  rw [Zsqrtd.norm_def]
  change 1*1-d*t*t=_
  ring

theorem norm_power (z : Zsqrtd d) (h : ℕ) : (z^h).norm=z.norm^h :=
  map_pow Zsqrtd.normMonoidHom z h

theorem norm_coprime (hh : IsCoprime z.norm y.norm) : IsCoprime z y := by
  have hs : IsCoprime (z.norm:Zsqrtd d) (y.norm:Zsqrtd d) := hh.intCast
  rw [Zsqrtd.norm_eq_mul_conj,Zsqrtd.norm_eq_mul_conj] at hs
  exact (hs.of_isCoprime_of_dvd_left (dvd_mul_right _ _)).of_isCoprime_of_dvd_right
    (dvd_mul_right _ _)

/-- If z has norm B^h and has the prescribed root modulo B, then z
divides the h-th power, with no unique factorization assumption. -/
theorem quadratic_split (hn : z.norm=B^h) (hc : IsCoprime B z.im)
    (ht : B ∣ z.im-z.re*t) : z ∣ alpha d t ^ h := by
  have h₁ : z ∣ (B:Zsqrtd d)^h := by
    rw [← Int.cast_pow,← hn,Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  have h₂ : IsCoprime z ((z.im:Zsqrtd d)^h) :=
    hc.intCast.pow.of_isCoprime_of_dvd_left h₁
  have h₃ : z ∣ ((z.im:Zsqrtd d)*alpha d t)-↑(z.im-z.re*t) := by
    refine ⟨↑t,?_⟩
    apply Zsqrtd.ext <;>
      simp only [Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_intCast,
        Zsqrtd.im_intCast,alpha] <;> ring
  have h₄ := h₃.trans (sub_dvd_pow_sub_pow _ _ h)
  have h₅ := h₁.trans (pow_dvd_pow_of_dvd (Int.cast_dvd_cast _ _ ht) h)
  have h₆ := dvd_add h₄ h₅
  rw [sub_add_cancel,mul_pow] at h₆
  exact h₂.dvd_of_dvd_mul_left h₆

theorem prime_split (hp : Prime q) (hf : f ≠ 0) (ht : q ∣ 1-d*t^2)
    (hn : z.norm=q^f) (hy : ¬q ∣ z.im) :
    z ∣ alpha d t ^ f ∨ star z ∣ alpha d t ^ f := by
  have hc := hp.coprime_iff_not_dvd.mpr hy
  have hw : q ∣ (z.im-z.re*t)*(z.im+z.re*t) := by
    have hq := dvd_mul_of_dvd_right ht (z.im^2)
    have h₁ : q ∣ z.norm := hn.symm ▸ dvd_pow_self _ hf
    have h₂ := dvd_sub hq (dvd_mul_of_dvd_left h₁ (t^2))
    rw [show (z.im-z.re*t)*(z.im+z.re*t)=z.im^2*(1-d*t^2)-z.norm*t^2 by
      rw [Zsqrtd.norm_def];ring]
    exact h₂
  rcases hp.dvd_or_dvd hw with hu|hu
  · exact Or.inl (quadratic_split hn hc hu)
  · right
    rcases z with ⟨x,y⟩
    rw [Zsqrtd.star_mk]
    apply quadratic_split (B := q)
    · rw [Zsqrtd.norm_def] at hn ⊢
      change x*x-d*y*y=_ at hn
      change x*x-d*(-y)*(-y)=_
      linear_combination hn
    · exact hc.neg_right
    · change q ∣ -y-x*t
      rw [show -y-x*t=-(y+x*t) by ring]
      exact dvd_neg.mpr hu

#print axioms quadratic_split
#print axioms prime_split

end DecimalFixedPoint.DecimalLift
