import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Bounds for the two real directions of the integer recurrence -/

namespace DecimalFixedPoint.Shared

variable {H T S L D w P F c x y V a b : ℝ} {j : ℕ}

/-- A uniform bound for the two initial coordinates. The small coordinate
is estimated by multiplying it by the large one. -/
theorem initial_size (hH : 1 ≤ H) (hT : 0 < T) (hS : 1 ≤ S)
    (hD : T^2 ≤ 4*D) (hw : w^2=D) (hw' : 0 ≤ w)
    (hx : 2*S ≤ x) (hx' : x ≤ 2*H*S) (hy : 0 ≤ y)
    (hF : |F| ≤ 2*H^2*T) (hc : |c| ≤ 4*H^3)
    (hF' : 2*|F| ≤ D) (hc' : |c| ≤ D)
    (hV : V = D*x+F) (he : y^2=D*x^2+2*F*x+c) :
    |V+w*y| ≤ 7*D*H*S ∧ |V-w*y| * S ≤ 20*H^4 := by
  have hd : 0 < D := by linarith only [hD,show 0 < T^2 by positivity]
  have hs : 0 < S := by linarith
  have h₁ : 2 ≤ x := by linarith
  have h₂ : 2*|F| ≤ D*x := by
    linarith only [hF',hd,mul_le_mul_of_nonneg_left h₁ hd.le]
  have h₃ : D*S ≤ V := by
    linarith only [hV,neg_le_abs F,h₂,mul_le_mul_of_nonneg_left hx hd.le]
  have h₄ : y ≤ 2*w*x := by
    have hsx : x+1 ≤ 3*x^2 := by nlinarith
    apply le_of_sq_le_sq _ (by
      have : 0 < x := by linarith
      positivity)
    rw [mul_pow,mul_pow,hw]
    linarith only [he,mul_le_mul_of_nonneg_right hF' (by linarith : 0≤x),
      mul_le_mul_of_nonneg_right (le_abs_self F) (by linarith : 0≤x),
      le_abs_self c,hc',mul_le_mul_of_nonneg_left hsx hd.le]
  have h₅ : D*S ≤ V+w*y := h₃.trans (le_add_of_nonneg_right (mul_nonneg hw' hy))
  have h₆ : 0 ≤ V+w*y := (by positivity : 0 ≤ D*S).trans h₅
  constructor
  · rw [abs_of_nonneg h₆]
    have hu : w*y ≤ 2*D*x := calc
      _ ≤ w*(2*w*x) := mul_le_mul_of_nonneg_left h₄ hw'
      _ = _ := by rw [← hw]; ring
    linarith only [hV,h₂,le_abs_self F,hu,mul_le_mul_of_nonneg_left hx' hd.le]
  · have hid : (V-w*y)*(V+w*y)=F^2-D*c := by
      rw [hV]
      calc
        _ = (D*x+F)^2-w^2*y^2 := by ring
        _ = _ := by rw [hw,he];ring
    have hup : |F^2-D*c| ≤ D*(20*H^4) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_pow,abs_mul,abs_of_pos hd]
      calc
        _ ≤ (2*H^2*T)^2+D*(4*H^4) := by
          refine add_le_add (by gcongr) (mul_le_mul_of_nonneg_left (hc.trans ?_) hd.le)
          gcongr
          norm_num
        _ = 4*H^4*T^2+D*(4*H^4) := by ring
        _ ≤ 4*H^4*(4*D)+D*(4*H^4) := by gcongr
        _ = _ := by ring
    apply le_of_mul_le_mul_left _ hd
    calc
      _ = |V-w*y| * (D*S) := by ring
      _ ≤ |V-w*y| * (V+w*y) := by gcongr
      _ = |F^2-D*c| := by rw [← hid,abs_mul,abs_of_nonneg h₆]
      _ ≤ _ := hup

theorem directions_size (hH : 1 ≤ H) (hT : 0 < T)
    (hl : T ≤ 2*L) (hl' : L ≤ 2*H*T) (hD : D ≤ 5*H^2*T^2)
    (he : |L^2-D| ≤ H) (hw : w^2=D) (hw' : 0 ≤ w) :
    |L-w| * T ≤ 2*H ∧ |L+w| ≤ 5*H*T := by
  have hp : 0 < H := by linarith
  have ha : 0 ≤ L+w := by linarith
  constructor
  · have hu : |L-w| * (L+w) = |L^2-D| := by
      rw [← abs_of_nonneg ha,← abs_mul,← hw]
      congr 1
      ring
    linarith only [hu,he,mul_le_mul_of_nonneg_left (by linarith : T ≤ 2*(L+w)) (abs_nonneg (L-w))]
  · have hu : w ≤ 3*H*T := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [hw]
      linarith only [hD,show 0 ≤ H^2*T^2 by positivity]
    rw [abs_of_nonneg ha]
    linarith

private theorem absorb (hH : 1000 ≤ H) (hj : 2 ≤ j) :
    200*H^4*(5*H)^j ≤ H^(4*j) := by
  have hp : 0 < H := by linarith
  have hu : (200:ℝ) ≤ 200^j := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 200 by norm_num) (show 1 ≤ j by omega)
  calc
    _ ≤ 200^j*H^4*(5*H)^j := by gcongr
    _ = (1000:ℝ)^j*H^(j+4) := by
      rw [mul_pow,pow_add]
      rw [show (1000:ℝ)=200*5 by norm_num,mul_pow]
      ring
    _ ≤ H^j*H^(j+4) := by gcongr
    _ = H^(j+(j+4)) := by rw [← pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

/-- Stop when both real directions are small. This lemma uses only
the two inequalities supplied by rounding the ratio of the two widths. -/
theorem stop_size (hH : 1000 ≤ H) (hT : 0 < T) (hS : 0 < S)
    (hD : T^2 ≤ 4*D) (hj : 2 ≤ j)
    (h₁ : H^(4*j)*S ≤ T^j) (h₂ : H^(4*j)*T^j ≤ T^2*S)
    (h₃ : H^(4*j) ≤ T)
    (h₄ : |a| * T ≤ 2*H) (h₅ : |b| ≤ 5*H*T)
    (h₆ : |x| ≤ 7*D*H*S) (h₇ : |y| * S ≤ 20*H^4)
    (h₈ : |F| ≤ 6*H^(j+3)*T)
    (he : 2*D*V=a^j*x+b^j*y-2*F) : |V| < 1 := by
  have hp : 0 < H := by linarith
  have hd : 0 < D := by linarith only [hD,show 0 < T^2 by positivity]
  have ht := absorb hH hj
  have hu : H ≤ H^4 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ H by linarith) (show 1 ≤ 4 by decide)
  have ha : 2*|a^j*x| ≤ D := by
    apply le_of_mul_le_mul_right _ (show 0 < T^j by positivity)
    rw [abs_mul,abs_pow]
    calc
      _ = 2*(|a| * T)^j*|x| := by rw [mul_pow];ring
      _ ≤ 2*(5*H)^j*(7*D*H^4*S) := by
        have he' : |a| * T ≤ 5*H := by linarith
        have hh : |x| ≤ 7*D*H^4*S := h₆.trans (by gcongr)
        gcongr
      _ = 14*H^4*(5*H)^j*S*D := by ring
      _ ≤ 200*H^4*(5*H)^j*S*D := by gcongr;norm_num
      _ ≤ H^(4*j)*S*D := by gcongr
      _ ≤ T^j*D := by gcongr
      _ = _ := by ring
  have hb : 2*|b^j*y| ≤ D := by
    apply le_of_mul_le_mul_right _ hS
    rw [abs_mul,abs_pow]
    calc
      _ = 2*|b|^j*(|y| * S) := by ring
      _ ≤ 2*(5*H*T)^j*(20*H^4) := by gcongr
      _ = 40*H^4*(5*H)^j*T^j := by rw [mul_pow (5*H) T];ring
      _ ≤ 50*H^4*(5*H)^j*T^j := by gcongr;norm_num
      _ ≤ D*S := by linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ T^j by positivity),
        h₂,mul_le_mul_of_nonneg_right hD hS.le]
  have hf : 4*|F| < D := by
    have hu' : 100*H^(j+3) ≤ T := by
      calc
        _ ≤ 200*H^4*(5*H)^j := by
          rw [show j+3=3+j by omega,pow_add,← mul_assoc]
          gcongr <;> linarith
        _ ≤ _ := ht.trans h₃
    linarith only [h₈,hD,mul_le_mul_of_nonneg_right hu' hT.le,
      show 0 < H^(j+3)*T by positivity]
  have hs : |2*D*V| ≤ |a^j*x| + |b^j*y| + 2*|F| := by
    rw [he]
    refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*D)] at hs
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [ha,hb,hf,hs,hd]

end DecimalFixedPoint.Shared
