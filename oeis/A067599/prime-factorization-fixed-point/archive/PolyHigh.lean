import PolyLow
import Mathlib.Algebra.Polynomial.Monic

/-! # The three highest coefficients of the quotient -/

namespace DecimalFixedPoint.PolyTail

noncomputable section

open Polynomial

variable {Q T : ℝ[X]} {j D d : ℕ} {l : List ℝ} {g a c : ℝ}

theorem factors_monic (l : List ℝ) : (factors l).Monic := by
  induction l with
  | nil => exact monic_one
  | cons r l ih => exact (monic_X_add_C r).mul ih

theorem factors_degree (l : List ℝ) : (factors l).natDegree = l.length := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have hm := factors_monic l
    rw [factors_cons,natDegree_mul (monic_X_add_C r).ne_zero hm.ne_zero,
      natDegree_X_add_C,ih,List.length_cons,add_comm]

theorem den_degree (hl : 0 < l.length) (g : ℝ) : (den l g).natDegree = l.length := by
  unfold den
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C,factors_degree];exact hl),
    factors_degree]

def second (l : List ℝ) : ℝ :=
  (l.sum^2 - (l.map (fun r => r^2)).sum)/2

theorem coeff_two (P Q : ℝ[X]) :
    (P*Q).coeff 2 = P.coeff 0*Q.coeff 2 + P.coeff 1*Q.coeff 1 + P.coeff 2*Q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.antidiagonal_eq_map]
  simp [Finset.sum_range_succ]
  rfl

theorem rev_small (h : j ≤ d) (Q : ℝ[X]) :
    (reflect d Q).coeff j = Q.coeff (d-j) := by
  rw [coeff_reflect,revAt_le h]

theorem rev_C (h : j < d) (x : ℝ) : (reflect d (C x)).coeff j = 0 := by
  rw [rev_small h.le,coeff_C,if_neg (show d-j ≠ 0 by omega)]

private theorem flip (r : ℝ) : reflect 1 (X+C r) = 1+C r*X := by
  rw [reflect_add,reflect_C,pow_one]
  have h : reflect 1 (X:ℝ[X]) = 1 := by
    simp
  rw [h]

theorem rev_three (l : List ℝ) :
    (reflect l.length (factors l)).coeff 0 = 1 ∧
    (reflect l.length (factors l)).coeff 1 = l.sum ∧
    (reflect l.length (factors l)).coeff 2 = second l := by
  induction l with
  | nil => norm_num [second,coeff_reflect,revAt,coeff_one]
  | cons r l ih =>
    rw [List.length_cons,add_comm,factors_cons,reflect_mul _ _
      (show (X+C r).natDegree ≤ 1 by simp) (factors_degree _).le,flip]
    obtain ⟨ha,hb,hc⟩ := ih
    simp only [mul_coeff_zero,mul_coeff_one,coeff_two,ha,hb,hc,coeff_add,coeff_C_mul,
      List.sum_cons,second,List.map_cons]
    norm_num [coeff_one,coeff_X]
    constructor <;> ring


theorem den_three (hl : 2 ≤ l.length) (hg : 0 < g) :
    (reflect l.length (den l g)).coeff 0 = 1 ∧
    (reflect l.length (den l g)).coeff 1 = l.sum ∧
    (reflect l.length (den l g)).coeff 2 ≤ second l := by
  obtain ⟨ha,hb,hc⟩ := rev_three l
  simp only [den,reflect_sub,coeff_sub,rev_C (show 0 < l.length by omega),
    rev_C (show 1 < l.length by omega),ha,hb,hc,sub_zero,true_and]
  apply sub_le_self
  rw [rev_small hl,coeff_C]
  split <;> positivity

theorem q_degree (h : Identity l g a c D T Q) (hl : 0 < l.length)
    (ht : T.natDegree ≤ l.length) : Q.natDegree ≤ D := by
  by_cases hn : Q = 0
  · simp [hn]
  have he := den_degree hl g
  have hz : den l g ≠ 0 := by
    intro hh
    rw [hh,natDegree_zero] at he
    omega
  have h₁ : (den l g * Q).natDegree ≤ l.length + D := by
    rw [h]
    apply natDegree_add_le_of_degree_le (by simp)
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_X_pow,add_comm]
    exact Nat.add_le_add_right ((natDegree_C_mul_le _ _).trans ht) _
  rw [natDegree_mul hz hn,he] at h₁
  omega

theorem top_eq (h : Identity l g a c D T Q) (hl : 0 < l.length)
    (ht : T.natDegree ≤ l.length) :
    reflect l.length (den l g)*reflect D Q =
      reflect (l.length+D) (C a)+C c * reflect l.length T := by
  rw [← reflect_mul _ _ (den_degree hl g).le (q_degree h hl ht),h,reflect_add,
    mul_comm (X^D),reflect_mul _ _ ((natDegree_C_mul_le c T).trans ht)
    (show ((X:ℝ[X])^D).natDegree ≤ D by simp),reflect_C_mul,reflect_monomial,revAt_le (le_refl _),
    Nat.sub_self,pow_zero,mul_one]


private theorem core {S E B B' W v L : ℝ}
    (hs : v ≤ S) (he : 2*E ≤ S^2-v^2)
    (hl : 2*W+2 < L) (hb : B ≤ 2+(S-v)) (hc : 1 ≤ W*B') (hw : 0 < W) :
    0 < (S^2-E-v*S)*L-(S-v)*B+B' := by
  have hx := sub_nonneg.mpr hs
  have hp : 0 < L := by linarith
  have hg : 0 < L*(S-v)^2/2-(S-v)*(2+(S-v))+B' := by
    apply pos_of_mul_pos_right _ hw.le
    have hi : 0 < (W*(S-v)-1)^2 + (W*(L-(2*W+2)))*(S-v)^2/2 := by
      rcases hx.eq_or_lt with h|h
      · rw [← h]
        norm_num
      · have h₁ := sub_pos.mpr hl
        positivity
    linarith only [hi,hc]
  have h₁ := mul_le_mul_of_nonneg_right he hp.le
  have h₂ := mul_le_mul_of_nonneg_left hb hx
  linarith only [hg,h₁,h₂]

theorem high (h : Identity l g a c D T Q) (hl : 2 ≤ l.length)
    (ht : T.natDegree ≤ l.length) (hg : 0 < g) (hc : 0 < c) (hd : 0 < D)
    {v W : ℝ} (hs : v ≤ l.sum) (he : v^2 ≤ (l.map (fun r => r^2)).sum)
    (hw : 0 < W)
    (hq₀ : 2*W+2 < (reflect l.length T).coeff 0)
    (hq₁ : (reflect l.length T).coeff 1 ≤ 2+(l.sum-v))
    (hq₂ : 1 ≤ W*(reflect l.length T).coeff 2) :
    0 < (reflect D Q).coeff 2 + v*(reflect D Q).coeff 1 := by
  obtain ⟨ha,hb,hg'⟩ := den_three hl hg
  have hu := top_eq h (by omega) ht
  have h₀ := congrArg (fun p : ℝ[X] => p.coeff 0) hu
  have h₁ := congrArg (fun p : ℝ[X] => p.coeff 1) hu
  have h₂ := congrArg (fun p : ℝ[X] => p.coeff 2) hu
  simp only [mul_coeff_zero,mul_coeff_one,coeff_two,coeff_add,coeff_C_mul,
    rev_C (show 0 < l.length+D by omega),rev_C (show 1 < l.length+D by omega),
    rev_C (show 2 < l.length+D by omega),ha,hb,one_mul,zero_add] at h₀ h₁ h₂
  norm_num only [coeff_C,if_pos,if_neg,zero_mul,add_zero] at h₀ h₁ h₂
  have he' : 2*(reflect l.length (den l g)).coeff 2 ≤ l.sum^2-v^2 := by
    unfold second at hg'
    linarith only [hg',he]
  have hp := mul_pos hc (core hs he' hq₀ hq₁ hq₂ hw)
  rw [h₀] at h₁ h₂
  have h₁' := eq_sub_of_add_eq h₁
  have h₂' := eq_sub_of_add_eq h₂
  rw [h₁'] at h₂'
  rw [h₁']
  linarith only [hp,h₂']

end

end DecimalFixedPoint.PolyTail

