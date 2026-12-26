import PolyCap
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! # Quantitative pseudo-division at a single integer -/

namespace DecimalFixedPoint.PolyTail

noncomputable section

open Polynomial

def Hit (p q : ℝ[X]) (n : ℕ) : Prop := ∃ z : ℤ, q.eval (n:ℝ) = p.eval (n:ℝ) * z

def cut (p q : ℝ[X]) :=
  C p.leadingCoeff*q - C q.leadingCoeff*p * X^(q.natDegree-p.natDegree)

variable {p q : ℝ[X]} {B H : ℝ} {n i : ℕ}

theorem Cap.cut (hp : Cap p H) (hq : Cap q B) : Cap (cut p q) (2*H*B) := by
  have hf := (hp.constant p.natDegree).mul hq
  have hs := ((hq.constant q.natDegree).mul hp).mul (Cap.pow (q.natDegree-p.natDegree))
  rw [show 2*H*B = H*B+B*H*1 by ring]
  exact hf.sub hs

theorem degree_cut (hd : 0 < p.natDegree) (hle : p.natDegree ≤ q.natDegree) :
    (cut p q).natDegree < q.natDegree := by
  suffices (cut p q).natDegree ≤ q.natDegree-1 by omega
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [cut,coeff_sub,coeff_C_mul,coeff_mul_X_pow',if_pos (by omega),coeff_C_mul]
  rcases eq_or_lt_of_le (by omega : q.natDegree ≤ j) with h|h
  · subst j
    rw [Nat.sub_sub_self hle]
    exact sub_eq_zero.mpr (mul_comm _ _)
  rw [coeff_eq_zero_of_natDegree_lt h,
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j-(q.natDegree-p.natDegree))]
  ring

theorem Hit.cut (hp : Cap p H) (hq : Cap q B) (h : Hit p q n) : Hit p (cut p q) n := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨s,hs⟩ := hp.whole p.natDegree
  obtain ⟨t,ht⟩ := hq.whole q.natDegree
  refine ⟨s*z-t*(n:ℤ)^(q.natDegree-p.natDegree),?_⟩
  simp only [PolyTail.cut,eval_sub,eval_mul,eval_C,eval_pow,eval_X,hz,leadingCoeff,hs,ht]
  push_cast
  ring

theorem divide_of_cut (hn : p ≠ 0) (hf : p ∣ cut p q) : p ∣ q := by
  obtain ⟨r,hr⟩ := hf
  have hs := sub_eq_iff_eq_add.mp hr
  refine ⟨C (p.leadingCoeff⁻¹)*(r+C q.leadingCoeff*X^(q.natDegree-p.natDegree)),?_⟩
  calc
    q = C p.leadingCoeff⁻¹ * (C p.leadingCoeff*q) := by
      rw [← mul_assoc,← map_mul,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hn),map_one,one_mul]
    _ = _ := by rw [hs];ring

theorem small_remainder (hp : Cap p H) (hq : Cap q B) (h : Hit p q n)
    (hx : 1 ≤ (n:ℝ)) (hd : q.natDegree < p.natDegree)
    (hs : 2*H < n) (ht : 2*B < n) : q = 0 := by
  by_contra hn
  have hp' : p ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨z,hz⟩ := h
  have hx' := zero_lt_one.trans_le hx
  have hl := hq.lower hn hx ht
  have hz' : (z:ℝ) ≠ 0 := by
    intro h₀
    rw [hz,h₀,mul_zero,abs_zero,mul_zero] at hl
    exact (pow_pos hx' _).not_ge hl.le
  have hu : |p.eval (n:ℝ)| ≤ |q.eval (n:ℝ)| := by
    rw [hz,abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) (abs_integer hz')
  have hv := pow_le_pow_right₀ hx (Nat.succ_le_of_lt hd)
  rw [pow_succ] at hv
  have hw := mul_lt_mul_of_pos_right ht (pow_pos hx' q.natDegree)
  linarith only [hp.lower hp' hx hs,hq.upper hx,hu,hv,hw]

theorem force (hp : Cap p H) (hq : Cap q B) (h : Hit p q n)
    (hx : 1 ≤ (n:ℝ)) (hd : 0 < p.natDegree) (hs : 2*H < n) (hh : 1 ≤ 2*H)
    (hb : 2*B*(2*H)^i < n) (hi : q.natDegree < p.natDegree+i) : p ∣ q := by
  have hn : p ≠ 0 := by rintro rfl;simp at hd
  induction i generalizing q B with
  | zero =>
    rw [pow_zero,mul_one] at hb
    rw [small_remainder hp hq h hx hi hs hb]
    exact dvd_zero _
  | succ i ih =>
    rcases lt_or_ge q.natDegree p.natDegree with hl|hl
    · have hk := le_mul_of_one_le_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hq.nonneg)
        (one_le_pow₀ hh (n := i+1))
      rw [small_remainder hp hq h hx hl hs (hk.trans_lt hb)]
      exact dvd_zero _
    · apply divide_of_cut hn
      apply ih (hp.cut hq) (Hit.cut hp hq h)
      · rw [pow_succ] at hb
        linarith only [hb]
      · have hc := degree_cut hd hl
        omega

end

end DecimalFixedPoint.PolyTail

