import ReverseCode

/-! # If the last factor is affine in its place value, all three
widths must grow at the same rate. Even signed lower terms are ruled out. -/

namespace DecimalFixedPoint.Reverse

open Polynomial
noncomputable section

variable {p r : ℝ[X]} {d e f k : ℕ}

private theorem row (hk : 0 < k) (hp : ∀ i, 0 < i → i < k → p.coeff i = 0) :
    (p*r).coeff k = p.coeff 0*r.coeff k+p.coeff k*r.coeff 0 := by
  rw [coeff_mul,Finset.Nat.antidiagonal_eq_map,Finset.sum_map]
  change ∑ i ∈ Finset.range (k+1), p.coeff i*r.coeff (k-i) = _
  rw [Finset.sum_range_succ,Nat.sub_self]
  congr 1
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hk),Nat.sub_zero]
  intro i hi hn
  rw [hp i (Nat.pos_of_ne_zero hn) (Finset.mem_range.mp hi),zero_mul]

private theorem sync (h : Data p r d f f) (hk : 0 < k) (hl : k < f) :
    h.a*(10*r.coeff k) =
      h.b*(h.V*((if k=d then h.B else 0)+10*p.coeff k)) := by
  have hd := h.hde
  have h₁ := h.above hk
  have h₂ := h.above (show 0 < k+f by omega)
  have hm : (word p r d f h.B h.V).coeff k = 10*r.coeff k := by
    simp only [word,coeff_add,coeff_mul_X_pow',if_neg hl.not_ge,coeff_C_mul,coeff_C,
      if_neg hk.ne',zero_add,add_zero]
  have hn : (word p r d f h.B h.V).coeff (k+f) =
      h.V*((if k=d then h.B else 0)+10*p.coeff k) := by
    have hr : r.natDegree < k+f := by rw [h.rd];omega
    rw [word,coeff_add,coeff_add,coeff_mul_X_pow,coeff_C_mul,coeff_add,coeff_add,
      coeff_C_mul_X_pow,coeff_C_mul,coeff_C,if_neg hk.ne',add_zero,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt hr,mul_zero,add_zero,coeff_C,
      if_neg (show k+f ≠ 0 by omega),add_zero]
  have hg : (p*r).natDegree < k+f+f :=
    natDegree_mul_le.trans_lt (by rw [h.pd,h.rd];omega)
  simp only [hm,h.below hk hl,mul_zero,zero_add] at h₁
  simp only [hn,coeff_eq_zero_of_natDegree_lt hg,mul_zero,add_zero] at h₂
  apply mul_left_cancel₀ h.hY.ne'
  linarith only [congrArg (h.a*·) h₁,congrArg (h.b*·) h₂]

private theorem lower (h : Data p r d f f) (hk : 0 < k) (hl : k < f) :
    p.coeff k = 0 ∧ r.coeff k = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hc := h.below hk hl
    rw [row hk (fun i hi hj => (ih i hj hi (hj.trans hl)).1)] at hc
    have hs := sync h hk hl
    obtain ⟨hp,hr,hb⟩ := h.positive
    have ha := h.ha
    have hv := h.hV
    have hm : 0 < 10*h.a*r.coeff 0+10*h.b*h.V*p.coeff 0 := by positivity
    have he : (10*h.a*r.coeff 0+10*h.b*h.V*p.coeff 0)*p.coeff k+
        h.b*h.V*p.coeff 0*(if k=d then h.B else 0) = 0 := by
      linarith only [congrArg (10*h.a*·) hc,congrArg (p.coeff 0*·) hs]
    by_cases heq : k=d
    · rw [if_pos heq,heq] at he
      have ht := h.topP
      have hB := h.hB
      exact False.elim ((by positivity : 0 <
        (10*h.a*r.coeff 0+10*h.b*h.V*p.coeff 0)*p.coeff d+
        h.b*h.V*p.coeff 0*h.B).ne' he)
    rw [if_neg heq,mul_zero,add_zero] at he
    have hz := (mul_eq_zero.mp he).resolve_left hm.ne'
    rw [hz,zero_mul,add_zero] at hc
    exact ⟨hz,(mul_eq_zero.mp hc).resolve_left hp.ne'⟩

theorem equal_widths (h : Data p r d e f) :
    d=f ∧ e=f ∧ ∀ k, 0 < k → k < f → p.coeff k=0 ∧ r.coeff k=0 := by
  have hw := h.width
  subst e
  refine ⟨h.hde.eq_or_lt.resolve_right ?_,rfl,fun _ => lower h⟩
  intro hl
  exact h.topP.ne' (lower h h.hd hl).1

end
end DecimalFixedPoint.Reverse
