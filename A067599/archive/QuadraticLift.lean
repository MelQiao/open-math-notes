import Mathlib.NumberTheory.Zsqrtd.Basic
import DecimalLift

/-! # The precise gain at a decimal prime in a quadratic norm -/

namespace DecimalFixedPoint.DecimalLift

variable {p f : ℕ}

theorem lift_core (hp : p.Prime) (hf : f ≠ 0) :
    ∃ m, ¬p ∣ m ∧ p^padicValNat p f*m = f := by
  refine ⟨f / p ^ f.factorization p,Nat.not_dvd_ordCompl hp hf,?_⟩
  rw [← Nat.factorization_def _ hp]
  exact Nat.ordProj_mul_ordCompl_eq_self f p

theorem int_power (hp : p.Prime) (n : ℕ) :
    padicValInt p ((p:ℤ)^n) = n := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← Nat.cast_pow,padicValInt.of_nat,padicValNat.pow,padicValNat.self hp.one_lt,mul_one]

variable {d : ℤ}

private theorem norm_unit {m : ℕ} (hp : p.Prime) (hm : ¬p ∣ m) (w : Zsqrtd d) :
    ¬(p:ℤ) ∣ ((m:Zsqrtd d)+p*w).norm := by
  intro h
  have hd : (p:ℤ) ∣ ((m:Zsqrtd d)+p*w).norm - (m:ℤ)^2 := by
    simp only [Zsqrtd.norm_def,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul,
      Zsqrtd.re_natCast,Zsqrtd.im_natCast]
    exact ⟨2*m*w.re + p*w.re^2 - d*p*w.im^2,by ring⟩
  have hh := dvd_sub h hd
  rw [sub_sub_cancel,← Nat.cast_pow,Int.natCast_dvd_natCast] at hh
  exact hm (hp.dvd_of_dvd_pow hh)

theorem norm_lift {z : Zsqrtd d} (hp : p=2 ∨ p=5) (hf : f ≠ 0)
    (hz : 20 ∣ z-1) (hc : (z-1).norm ≠ 0) :
    padicValInt p (z^f-1).norm = padicValInt p (z-1).norm + 2*padicValNat p f := by
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨m,hm,he⟩ := lift_core pp hf
  obtain ⟨w,hw⟩ := decimal_lift hz hp (padicValNat p f) m
  rw [he] at hw
  have hu := norm_unit pp hm w
  have hv : ((m:Zsqrtd d)+p*w).norm ≠ 0 := fun h => hu (by rw [h]; exact dvd_zero _)
  have hn : ((p:ℤ) ^ padicValNat p f) ≠ 0 :=
    pow_ne_zero _ (Int.natCast_ne_zero.mpr pp.ne_zero)
  rw [hw,Zsqrtd.norm_mul,Zsqrtd.norm_mul,← Nat.cast_pow,Zsqrtd.norm_natCast,
    Nat.cast_pow,padicValInt.mul (mul_ne_zero hc (mul_ne_zero hn hn)) hv,
    padicValInt.mul hc (mul_ne_zero hn hn),padicValInt.mul hn hn,
    int_power pp,padicValInt.eq_zero_of_not_dvd hu]
  omega

#print axioms norm_lift

end DecimalFixedPoint.DecimalLift
