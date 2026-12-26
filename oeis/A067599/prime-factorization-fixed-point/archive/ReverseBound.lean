import ReverseCode
import PolyCap

/-! # An integer value at a large argument forces the polynomial equation -/

namespace DecimalFixedPoint.Reverse

open Polynomial PolyTail
noncomputable section

/-- A common denominator and the sum of the absolute integer coefficients
after clearing it are both at most H. -/
def Size (p : ℝ[X]) (H : ℝ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ H ∧ Cap (C (d:ℝ)*p) H

variable {p r : ℝ[X]} {u v h x : ℝ}

theorem Size.of_cap (hp : Cap p h) (hu : 1 ≤ h) : Size p h :=
  ⟨1,by decide,by simpa using hu,by simpa using hp⟩

theorem Size.nat (n : ℕ) (hn : (n:ℝ) ≤ h) (hu : 1 ≤ h) : Size (C (n:ℝ)) h :=
  of_cap ((Cap.nat n).raise hn) hu

theorem Size.pow (n : ℕ) : Size (X^n) 1 := of_cap (Cap.pow n) le_rfl

theorem Size.mul (hp : Size p u) (hr : Size r v) : Size (p*r) (u*v) := by
  obtain ⟨a,ha,h₁,hp⟩ := hp
  obtain ⟨b,hb,h₂,hr⟩ := hr
  refine ⟨a*b,Nat.mul_pos ha hb,?_,?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul h₁ h₂ (by positivity) hp.nonneg
  · rw [Nat.cast_mul,map_mul,mul_mul_mul_comm]
    exact hp.mul hr

theorem Size.add (hp : Size p u) (hr : Size r v) : Size (p+r) (2*u*v) := by
  obtain ⟨a,ha,h₁,hp⟩ := hp
  obtain ⟨b,hb,h₂,hr⟩ := hr
  refine ⟨a*b,Nat.mul_pos ha hb,?_,?_⟩
  · rw [Nat.cast_mul]
    have h := mul_le_mul h₁ h₂ (by positivity) hp.nonneg
    linarith only [h,mul_nonneg hp.nonneg hr.nonneg]
  · rw [Nat.cast_mul,map_mul,mul_add,mul_comm (C (a:ℝ)),mul_assoc,
      mul_comm (C (b:ℝ)) (C (a:ℝ)),mul_assoc]
    have h := (((Cap.nat b).raise h₂).mul hp).add (((Cap.nat a).raise h₁).mul hr)
    exact h.raise (by apply le_of_eq;ring)

theorem Size.neg (hp : Size p u) : Size (-p) u := by
  obtain ⟨a,ha,h₁,hp⟩ := hp
  exact ⟨a,ha,h₁,by rw [mul_neg];exact hp.neg⟩

theorem Size.sub (hp : Size p u) (hr : Size r v) : Size (p-r) (2*u*v) := by
  rw [sub_eq_add_neg]
  exact hp.add hr.neg

theorem Size.vanish (hp : Size p u) (hx : 1 ≤ x) (hu : 2*u < x)
    (he : p.eval x = 0) : p = 0 := by
  obtain ⟨d,hd,_,hc⟩ := hp
  by_contra hn
  have hz : C (d:ℝ)*p ≠ 0 := mul_ne_zero (by simpa using hd.ne') hn
  have hl := hc.lower hz hx hu
  rw [eval_mul,he,mul_zero,abs_zero,mul_zero] at hl
  exact (pow_nonneg (zero_le_one.trans hx) _).not_gt hl

variable {d e f : ℕ} {m B V Y a b : ℝ}

theorem identity (hx : 1 ≤ x) (hh : 10 ≤ h) (hs : 512*h^13 < x)
    (hp : Size p h) (hr : Size r h) (hm : Size (C m) h) (hB : Size (C B) h)
    (hV : Size (C V) h) (hY : Size (C Y) h) (ha : Size (C a) h) (hb : Size (C b) h)
    (he : (m*(p.eval x*r.eval x)-10)*(a*x^f+b) =
      Y*(V*(B*x^d+10*p.eval x+1)*x^e+10*r.eval x+1)*x^f+1) :
    (C a*mass p r m)*X^f+C b*mass p r m = (C Y*word p r d e B V)*X^f+C 1 := by
  have h₁ : Size (C 1) 1 := by simpa using Size.nat 1 (h:=1) (by simp) le_rfl
  have h₀ : Size (C 10) h := by
    simpa using Size.nat 10 (h:=h) (by simpa using hh) (by linarith)
  have hmass := (hm.mul (hp.mul hr)).sub h₀
  have hw := ((((hV.mul (((hB.mul (Size.pow d)).add (h₀.mul hp)).add h₁)).mul
    (Size.pow e)).add (h₀.mul hr)).add h₁)
  have hz := ((((ha.mul (Size.pow f)).add hb).mul hmass).sub
    (((hY.mul hw).mul (Size.pow f)).add h₁))
  rw [← sub_eq_zero,show C a*mass p r m*X^f+C b*mass p r m =
      (C a*X^f+C b)*mass p r m by ring]
  apply hz.vanish hx
  · convert hs using 1
    ring
  · simp only [eval_sub,eval_add,eval_mul,eval_C,eval_X,eval_pow]
    linarith only [he]

end
end DecimalFixedPoint.Reverse
