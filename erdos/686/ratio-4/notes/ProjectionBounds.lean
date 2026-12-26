import Mathlib.NumberTheory.Chebyshev

/-!
# Quadratic weights for the ratio-four problem

The grid spacing after rescaling is two. A block of length k has k / q
complete periods for the divisibility condition q ∣ x. The lemmas in this
file bound the contributions of one period class, including a repeated
entry on the side with fewer multiples.
-/

noncomputable section
namespace Erdos686.Projection

def root3 : ℝ := Real.sqrt 3

lemma root_sq : root3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma root_bounds : 1.7320508 ≤ root3 ∧ root3 ≤ 1.7320509 := by
  have h : 0 ≤ root3 := Real.sqrt_nonneg _
  constructor <;> nlinarith [root_sq]

def upper (t c : ℝ) : ℝ := 2 * (c * t ^ 2 - (c ^ 3 - c) / 3)

def lower (w j : ℝ) : ℝ := 2 * j * (j + 1) * (3 * w - 2 * j - 1) / 3

def loss (m : ℕ) : ℝ :=
  if m % 2 = 0 then 2 * (m : ℝ) / (m + 1) else 0

def allowance (m : ℕ) : ℝ :=
  (if 1 ≤ m then 1 else 0) + (if 2 ≤ m then 2/5 else 0) + (if 3 ≤ m then 1/10 else 0)

def saving (m : ℕ) : ℝ := 2 * (root3 - 1) * ((m : ℝ) - allowance m)

lemma upper_le {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) :
    upper t c ≤ 4 * t ^ 3 / 3 + 2 * c / 3 := by
  unfold upper
  linarith only [mul_nonneg (sq_nonneg (t - c)) (show 0 ≤ 2*t + c by positivity)]

lemma lower_ge {w j : ℝ} (hj : 0 ≤ j) (hl : j ≤ w) (hu : w ≤ j + 1) :
    2 * (w ^ 3 - w) / 3 ≤ lower w j := by
  unfold lower
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
    (show 0 ≤ w + 1 + 2 * j by linarith)]

private lemma lower_root {t j : ℝ} (hj : 0 ≤ j) (hl : j ≤ root3 * t)
    (hu : root3 * t ≤ j + 1) :
    2 * root3 * t ^ 3 - 2 * root3 * t / 3 ≤ lower (root3 * t) j := by
  have h := lower_ge hj hl hu
  rw [mul_pow, show root3 ^ 3 = 3 * root3 by rw [pow_succ, root_sq]] at h
  linarith only [h]

private lemma allowance_low {m : ℕ} (hm : 2 ≤ m) : 7/5 ≤ allowance m := by
  simp only [allowance, if_pos hm, if_pos (show 1 ≤ m by omega)]
  split <;> norm_num

lemma equal_count {t c j : ℝ} {m : ℕ} (hm : 2 ≤ m) (hl : (m : ℝ) ≤ t)
    (hu : t ≤ m + 1) (hc : 0 ≤ c) (hc' : c ≤ t + 1)
    (hj : 0 ≤ j) (hjl : j ≤ root3 * t) (hju : root3 * t ≤ j + 1) :
    2 * upper t c + saving m * t ^ 2 ≤ lower t m + lower (root3 * t) j := by
  have ht : 2 ≤ t := le_trans (by exact_mod_cast hm) hl
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨rl, ru⟩ := root_bounds
  have e : (m : ℝ) - allowance m ≤ t - 7/5 := by linarith [allowance_low hm]
  have eb := mul_le_mul_of_nonneg_right e
    (show 0 ≤ 2 * (root3 - 1) * t ^ 2 from
      mul_nonneg (by linarith only [rl]) (sq_nonneg _))
  have ef : (2 + 2 * root3 / 3) * t + 4/3 ≤ 2 * (root3 - 1) * (7/5) * t^2 := by
    linarith only [mul_le_mul_of_nonneg_right ru ht0, mul_le_mul_of_nonneg_right rl
      (sq_nonneg t), mul_le_mul_of_nonneg_right ht ht0, ht]
  unfold saving
  linarith only [upper_le ht0 hc, hc', eb, ef, lower_root hj hjl hju,
    lower_ge (Nat.cast_nonneg m) hl hu]

private lemma different_large {t j : ℝ} {m : ℕ} (hm : 6 ≤ m) (hl : (m : ℝ) ≤ t)
    (hj : 0 ≤ j) (hjl : j ≤ root3 * t) (hju : root3 * t ≤ j + 1) :
    (4 * (m + 1 : ℝ) + saving m) * t ^ 2 - 2 * m * (m + 1 : ℝ) * t - loss m
      ≤ lower (root3 * t) j := by
  have ht : 6 ≤ t := le_trans (by exact_mod_cast hm) hl
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨rl, ru⟩ := root_bounds
  have hm' : allowance m = 3/2 := by
    norm_num [allowance, show 1 ≤ m by omega, show 2 ≤ m by omega, show 3 ≤ m by omega]
  have h1 : 0 ≤ (root3 - 1) * t - 1 + (t - m) := by
    linarith only [mul_le_mul_of_nonneg_right rl ht0, ht, hl]
  have h2 : 0 ≤ (3 * (root3 - 1) - 2) * t - 2 * root3 / 3 := by
    linarith only [mul_le_mul_of_nonneg_right rl ht0, ht, ru]
  have h3 : 0 ≤ loss m := by unfold loss; split <;> positivity
  rw [saving, hm']
  linarith only [mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr hl)) h1,
    mul_nonneg ht0 h2, h3, lower_root hj hjl hju]


private lemma quad {a b c l u t : ℝ} (ha : 0 ≤ a) (hl : l ≤ t) (hu : t ≤ u)
    (hl' : a * l^2 + b * l + c ≤ 0) (hu' : a * u^2 + b * u + c ≤ 0) :
    a * t^2 + b * t + c ≤ 0 := by
  have h := mul_nonneg ha (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
  rcases le_total 0 (a * (l + u) + b) with h' | h'
  · linarith only [hu', h, mul_nonneg (sub_nonneg.mpr hu) h']
  · linarith only [hl', h, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) h']

private def qa (m : ℕ) : ℝ :=
  4 * (m + 1 : ℝ) + 2 * (1.7320509 - 1) * (m - allowance m)

private def qb (m j : ℕ) : ℝ :=
  -2 * m * (m + 1 : ℝ) - 2 * j * (j + 1 : ℝ) * 1.7320508

private def qc (m j : ℕ) : ℝ :=
  -loss m + 2 * j * (j + 1 : ℝ) * (2 * j + 1 : ℝ) / 3

private def ql (m j : ℕ) := max (m : ℝ) (j / 1.7320509 : ℝ)

private def qu (m j : ℕ) := min (m + 1 : ℝ) (((j : ℝ) + 1) / 1.7320508)

private lemma ends {m j : ℕ} (h0 : 2 ≤ m) (h1 : m ≤ 5)
    (h2 : 1.7320508 * (m : ℝ) ≤ j + 1) (h3 : (j : ℝ) ≤ 1.7320509 * (m + 1 : ℝ)) :
    qa m * ql m j ^ 2 + qb m j * ql m j + qc m j ≤ 0 ∧
    qa m * qu m j ^ 2 + qb m j * qu m j + qc m j ≤ 0 := by
  have jl : 3 ≤ j := by
    suffices (2 : ℝ) < j by
      have : 2 < j := by exact_mod_cast this
      omega
    linarith [show (2 : ℝ) ≤ m by exact_mod_cast h0]
  have ju : j ≤ 10 := by
    suffices (j : ℝ) < 11 by
      have : j < 11 := by exact_mod_cast this
      omega
    linarith [show (m : ℝ) ≤ 5 by exact_mod_cast h1]
  interval_cases m <;> interval_cases j <;>
    norm_num at h2 <;> norm_num at h3 <;>
    norm_num [qa, qb, qc, ql, qu, loss, allowance, max_def, min_def]

private lemma different_small {t : ℝ} {m j : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (hl : (m : ℝ) ≤ t) (hu : t ≤ m + 1)
    (hjl : (j : ℝ) ≤ root3 * t) (hju : root3 * t ≤ j + 1) :
    (4 * (m + 1 : ℝ) + saving m) * t ^ 2 - 2 * m * (m + 1 : ℝ) * t - loss m
      ≤ lower (root3 * t) j := by
  have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg m) hl
  obtain ⟨rl, ru⟩ := root_bounds
  have he : 0 ≤ (m : ℝ) - allowance m := by
    have h : (2:ℝ) ≤ m := by exact_mod_cast hm
    unfold allowance
    split_ifs <;> linarith
  have h2 : 1.7320508 * (m : ℝ) ≤ j + 1 := by
    linarith only [hl, mul_le_mul_of_nonneg_right rl ht0, hju]
  have h3 : (j : ℝ) ≤ 1.7320509 * (m + 1 : ℝ) := by
    linarith only [hu, mul_le_mul_of_nonneg_right ru ht0, hjl]
  obtain ⟨el, eu⟩ := ends hm hm' h2 h3
  have bl : ql m j ≤ t := by
    apply max_le hl
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1.7320509)]
    linarith only [hjl, mul_le_mul_of_nonneg_right ru ht0]
  have bu : t ≤ qu m j := by
    apply le_min hu
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1.7320508)]
    linarith only [hju, mul_le_mul_of_nonneg_right rl ht0]
  have ha : 0 ≤ qa m := by
    unfold qa
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num) he)
  have h := quad ha bl bu el eu
  unfold qa qb qc at h
  unfold saving lower
  linarith only [h, mul_le_mul_of_nonneg_right ru (mul_nonneg he (sq_nonneg t)),
    mul_le_mul_of_nonneg_right rl (show 0 ≤ (j:ℝ) * (j + 1) * t by positivity)]

lemma different_count {t : ℝ} {m j : ℕ} (hm : 2 ≤ m) (hl : (m : ℝ) ≤ t)
    (hu : t ≤ m + 1) (hjl : (j : ℝ) ≤ root3 * t) (hju : root3 * t ≤ j + 1) :
    upper t m + upper t (m + 1) + 2 * t^2 - loss m + saving m * t^2 ≤
      lower t m + lower (root3 * t) j := by
  have e : (4 * (m + 1 : ℝ) + saving m) * t ^ 2 - 2 * m * (m + 1 : ℝ) * t - loss m
      ≤ lower (root3 * t) j := by
    rcases le_or_gt 6 m with h | h
    · exact different_large h hl (Nat.cast_nonneg j) hjl hju
    · exact different_small hm (by omega) hl hu hjl hju
  unfold lower at e
  unfold upper lower
  linarith only [e]

end Erdos686.Projection
