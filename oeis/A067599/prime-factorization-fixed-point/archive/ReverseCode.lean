import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A polynomial identity for three terminal primes, with the last prescribed -/

namespace DecimalFixedPoint.Reverse

open Polynomial
noncomputable section

def word (p r : ℝ[X]) (d e : ℕ) (B V : ℝ) :=
  (C V*(C B*X^d+C 10*p+C 1))*X^e+C 10*r+C 1

def mass (p r : ℝ[X]) (m : ℝ) := C m*(p*r)-C 10

/-- Place values are U X^d, V X^e and Y X^f. The code of the fixed
prefix times U is B. The final prime is a X^f + b. No hypothesis on
the signs of lower coefficients of p or r is imposed. -/
structure Data (p r : ℝ[X]) (d e f : ℕ) where
  m : ℝ
  B : ℝ
  V : ℝ
  Y : ℝ
  a : ℝ
  b : ℝ
  hm : 0 < m
  hB : 0 < B
  hV : 0 < V
  hY : 0 < Y
  ha : 0 < a
  hd : 0 < d
  hde : d ≤ e
  hef : e ≤ f
  pd : p.natDegree = d
  rd : r.natDegree = e
  topP : 0 < p.coeff d
  topR : 0 < r.coeff e
  atPoint : ∃ x : ℝ, 0 < x ∧ 0 < p.eval x ∧ 0 < r.eval x ∧ 0 < a*x^f+b
  eqn : (C a*mass p r m)*X^f + C b*mass p r m =
    (C Y*word p r d e B V)*X^f+C 1

variable {p r : ℝ[X]} {d e f : ℕ}

theorem Data.positive (h : Data p r d e f) :
    0 < p.coeff 0 ∧ 0 < r.coeff 0 ∧ 0 < h.b := by
  let g (x : ℝ) := min (p.eval x) (min (r.eval x) (h.a*x^f+h.b))
  have hc : Continuous g :=
    p.continuous.min (r.continuous.min ((continuous_const.mul
      (continuous_id.pow f)).add continuous_const))
  obtain ⟨x,hx,hp,hr,hq⟩ := h.atPoint
  have hg : 0 < g x := lt_min hp (lt_min hr hq)
  have hf := h.hd.trans_le (h.hde.trans h.hef)
  suffices ht : 0 < g 0 by
    simpa only [g,lt_min_iff,coeff_zero_eq_eval_zero,zero_pow hf.ne',mul_zero,zero_add] using ht
  by_contra! hu
  obtain ⟨y,hy,hz⟩ := intermediate_value_Icc hx.le hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (g 0) (g x) from ⟨hu,hg.le⟩)
  have hy' := hy.1
  have hm : 0 ≤ g y := hz.ge
  obtain ⟨hp',hr',hq'⟩ := (le_min_iff.mp hm).imp_right le_min_iff.mp
  have hz' : p.eval y*r.eval y*(h.a*y^f+h.b) = 0 := by
    unfold g at hz
    rcases min_choice (p.eval y) (min (r.eval y) (h.a*y^f+h.b)) with h₁|h₁
    · rw [← h₁,hz,zero_mul,zero_mul]
    rw [h₁] at hz
    rcases min_choice (r.eval y) (h.a*y^f+h.b) with h₂|h₂
    · rw [← h₂,hz,mul_zero,zero_mul]
    rw [← h₂,hz,mul_zero]
  have he := congrArg (fun P : ℝ[X] => P.eval y) h.eqn
  simp only [mass,word,eval_add,eval_mul,eval_sub,eval_C,eval_X,eval_pow] at he
  have hw : 0 ≤ h.Y*(h.V*(h.B*y^d+10*p.eval y+1)*y^e+10*r.eval y+1)*y^f := by
    have := h.hV
    have := h.hY
    have := h.hB
    positivity
  linarith only [he,hw,hq',congrArg (h.m*·) hz']

theorem Data.below (h : Data p r d e f) {k : ℕ} (hk : 0 < k) (hl : k < f) :
    (p*r).coeff k = 0 := by
  have hc := congrArg (fun P : ℝ[X] => P.coeff k) h.eqn
  simp only [coeff_add,coeff_mul_X_pow',if_neg hl.not_ge,coeff_C_mul,coeff_C,
    if_neg hk.ne',zero_add,mass,coeff_sub,sub_zero] at hc
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left h.positive.2.2.ne')).resolve_left h.hm.ne'

theorem Data.above (h : Data p r d e f) {k : ℕ} (hk : 0 < k) :
    h.a*(h.m*(p*r).coeff k)+h.b*(h.m*(p*r).coeff (k+f)) =
    h.Y*(word p r d e h.B h.V).coeff k := by
  have hc := congrArg (fun P : ℝ[X] => P.coeff (k+f)) h.eqn
  simpa only [coeff_add,coeff_mul_X_pow,coeff_C_mul,mass,coeff_sub,coeff_C,if_neg hk.ne',
    if_neg (show k+f ≠ 0 by omega),sub_zero,add_zero] using hc

theorem Data.width (h : Data p r d e f) : e=f := by
  have hd := h.hd
  have hde := h.hde
  have he := hd.trans_le hde
  by_contra hne
  have hl := h.hef.lt_of_ne hne
  have hi := h.above he
  have hf : (p*r).natDegree < e+f := natDegree_mul_le.trans_lt
    (by rw [h.pd,h.rd];omega)
  have hw : (word p r d e h.B h.V).coeff e =
      h.V*(10*p.coeff 0+1)+10*r.coeff e := by
    rw [word,coeff_add,coeff_add,coeff_mul_X_pow',if_pos le_rfl,Nat.sub_self]
    simp only [coeff_C_mul,coeff_add,coeff_C,coeff_X_pow,if_neg he.ne',
      if_neg hd.ne,if_true,zero_add,add_zero,mul_zero]
  simp only [h.below he hl,coeff_eq_zero_of_natDegree_lt hf,hw,mul_zero,zero_add] at hi
  have := h.hY
  have := h.hV
  have := h.positive.1
  have := h.topR
  exact (by positivity : 0 < h.Y*(h.V*(10*p.coeff 0+1)+10*r.coeff e)).ne hi

end
end DecimalFixedPoint.Reverse
