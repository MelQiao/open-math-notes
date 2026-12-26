import PolyHigh
import PolyRoot

/-! # The incompatible coefficient inequalities -/

namespace DecimalFixedPoint.PolyTail

noncomputable section

open Polynomial

variable {Q T : ℝ[X]} {D : ℕ} {l : List ℝ} {g a c W r : ℝ}

theorem clash (h : Identity l g a c D T Q) (hl : 2 ≤ l.length)
    (ht : T.natDegree ≤ l.length) (hg : 0 < g) (ha : 0 < a) (hc : 0 < c) (hd : 0 < D)
    (hp : ∀ x ∈ l, 0 < x) (hc₀ : g < l.prod)
    (hr : r ∈ l) (hw : 0 < W)
    (hq₀ : 2*W+2 < (reflect l.length T).coeff 0)
    (hq₁ : (reflect l.length T).coeff 1 ≤ 2+(l.sum-r))
    (hq₂ : 1 ≤ W*(reflect l.length T).coeff 2) : False := by
  obtain ⟨y,z,hy⟩ := List.append_of_mem hr
  have hs : r ≤ l.sum := by
    have h₁ : 0 ≤ y.sum := List.sum_nonneg (by
      intro x hx
      exact (hp x (by rw [hy];simp [hx])).le)
    have h₂ : 0 ≤ z.sum := List.sum_nonneg (by
      intro x hx
      exact (hp x (by rw [hy];simp [hx])).le)
    rw [hy,List.sum_append,List.sum_cons]
    linarith
  have he : r^2 ≤ (l.map (fun x => x^2)).sum := by
    have h₀ (w : List ℝ) : 0 ≤ (w.map (fun x => x^2)).sum := by
      apply List.sum_nonneg
      intro v hv
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
      exact sq_nonneg _
    rw [hy,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    linarith [h₀ y,h₀ z]
  have hp₁ := hp r hr
  have h₀ := high h hl ht hg hc hd (hp₁.le.trans hs)
    (by rw [zero_pow (by decide : 2 ≠ 0)];exact (sq_nonneg r).trans he)
    hw hq₀ (by linarith) hq₂
  rw [zero_mul,add_zero] at h₀
  have hl₀ : 0 < l.length := by omega
  have hl' : l ≠ [] := by rintro rfl; simp at hl₀
  by_cases hD : D < 2
  · have hdq := lt_of_le_of_lt (q_degree h hl₀ ht) hD
    rw [coeff_reflect,revAt_eq_self_of_lt hD,coeff_eq_zero_of_natDegree_lt hdq] at h₀
    exact lt_irrefl _ h₀
  have h₂ := high h hl ht hg hc hd hs he hw hq₀ hq₁ hq₂
  let j := D-2
  have hj : j+1 < D := by omega
  rw [rev_small (by omega : 2 ≤ D)] at h₀
  rw [rev_small (by omega : 2 ≤ D),rev_small (by omega : 1 ≤ D),
    show D-1 = j+1 by omega] at h₂
  have hl₁ := low h hl' hp hg hc₀ ha (show j < D by omega)
  have hl₂ := low_slope h hp hg hc₀ ha hj hr
  have hsgn : 0 < (-1:ℝ)^j := pos_of_mul_pos_left hl₁ h₀.le
  have hk := mul_pos hsgn h₂
  unfold alt at hl₂
  rw [pow_succ] at hl₂
  change 0 < (-1:ℝ)^j * (Q.coeff j+r*Q.coeff (j+1)) at hk
  linarith only [hk,hl₂]

/-- A sufficient condition on the three highest coefficients of the
numerator before the shift. The sign test on the right is needed only
after all the offsets have been shown to be positive. -/
theorem impossible (h : Identity l g a c D T Q) (hl : 2 ≤ l.length)
    (ht : T.natDegree ≤ l.length) (hg : 0 < g) (ha : 0 < a) (hc : 0 < c) (hd : 0 < D)
    (hn : Nonnegative l T) (hw : 0 < W)
    (htop : (∀ x ∈ l, 0 < x) →
      ∃ r ∈ l, 2*W+2 < (reflect l.length T).coeff 0 ∧
        (reflect l.length T).coeff 1 ≤ 2+(l.sum-r) ∧
        1 ≤ W*(reflect l.length T).coeff 2) : False := by
  obtain ⟨hp,h₀⟩ := offsets h (by omega) hg ha hc hn
  obtain ⟨r,hr,h₁,h₂,h₃⟩ := htop hp
  exact clash h hl ht hg ha hc hd hp h₀ hr hw h₁ h₂ h₃

end

end DecimalFixedPoint.PolyTail

