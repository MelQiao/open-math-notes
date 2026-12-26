import Erdos686.OddLinear

/-!
# Nonvanishing near a point at infinity

The array w has row i, column j equal to the coefficient of X^i Y^j.
Only the first N rows are used. Its highest degree gives a nonzero
linear form in the powers of the positive k-th root of four.
-/

noncomputable section
open Finset
namespace Erdos686.OddLength

def value {k : ℕ} (w : ℕ → Fin k → ℤ) (N x y : ℕ) : ℤ :=
  ∑ j, ∑ i ∈ range N, w i j * x^i * y^j.val

def size (k N A : ℕ) := k * N * A * 2^k

def safe (k N A : ℕ) := formBound k (N*A) * (size k N A * (k^2+1))

private lemma pow_error {x z a : ℝ} {k : ℕ} (hx : 0 ≤ x) (hz : |z| ≤ 2)
    (ha : |a| ≤ 2) (h : x * |z-a| ≤ k) (j : ℕ) :
    x * |z^j-a^j| ≤ (j:ℝ) * k * 2^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hb : |a^j| ≤ (2:ℝ)^j := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha _
    calc
      _ = x * |(z^j-a^j)*z + a^j*(z-a)| := by congr 2; ring
      _ ≤ x * (|(z^j-a^j)*z| + |a^j*(z-a)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hx
      _ = x * |z^j-a^j| * |z| + |a^j| * (x * |z-a|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ ((j:ℝ) * k * 2^j) * 2 + 2^j * k := by gcongr
      _ ≤ _ := by
        rw [pow_succ, Nat.cast_succ]
        linarith only [show 0 ≤ (2:ℝ)^j * k by positivity]

private lemma term_error {x z a : ℝ} {k A : ℕ} (hx : 1 ≤ x)
    (hz : |z| ≤ 2) (ha : |a| ≤ 2) (h : x * |z-a| ≤ k)
    (i d : ℕ) (j : Fin k) (c : ℤ) (hc : |c| ≤ (A:ℤ)) (hd : c ≠ 0 → i+j.val ≤ d) :
    |x * ((c:ℝ)*x^i*(x*z)^j.val -
      x^d * (↑(if i+j.val = d then c else 0) : ℝ) * a^j.val)| ≤
      (A:ℝ) * 2^k * ((k:ℝ)^2+1) * x^d := by
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hc' : |(c:ℝ)| ≤ A := by exact_mod_cast hc
  by_cases ht : c = 0
  · simp only [ht, ite_self, Int.cast_zero, zero_mul, mul_zero, sub_self, abs_zero]
    positivity
  by_cases he : i+j.val = d
  · rw [if_pos he, ← he, show x * ((c:ℝ)*x^i*(x*z)^j.val -
        x^(i+j.val)*(c:ℝ)*a^j.val) = c*x^(i+j.val) * (x*(z^j.val-a^j.val)) by
          rw [mul_pow, pow_add]; ring,
        abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx' _), abs_of_nonneg hx']
    have hj : (j.val:ℝ) ≤ k := by exact_mod_cast j.isLt.le
    have hm := (pow_error hx' hz ha h j.val).trans
      (show (j.val:ℝ)*k*2^j.val ≤ (k:ℝ)*k*2^k by gcongr <;> first | exact j.isLt.le | norm_num)
    calc
      _ ≤ (A:ℝ)*x^(i+j.val) * ((k:ℝ)*k*2^k) := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ (A:ℝ) * 2^k * x^(i+j.val) by positivity]
  · have hi : i+j.val+1 ≤ d := by have := hd ht; omega
    rw [if_neg he, Int.cast_zero, mul_zero, zero_mul, sub_zero, mul_pow,
      show x * ((c:ℝ)*x^i*(x^j.val*z^j.val)) = c*z^j.val*x^(i+j.val+1) by
        rw [pow_succ,pow_add]; ring,
      abs_mul, abs_mul, abs_pow, abs_of_nonneg (pow_nonneg hx' _)]
    calc
      _ ≤ (A:ℝ)*2^k*x^d := by
        have ht' := (pow_le_pow_left₀ (abs_nonneg _) hz j.val).trans
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) j.isLt.le)
        exact mul_le_mul (mul_le_mul hc' ht' (by positivity) (by positivity))
          (pow_le_pow_right₀ hx hi) (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_left (sq_nonneg _))) (by positivity)

private lemma top {k N : ℕ} (w : ℕ → Fin k → ℤ)
    (hne : ∃ i < N, ∃ j, w i j ≠ 0) :
    ∃ d : ℕ, (∀ i < N, ∀ j : Fin k, w i j ≠ 0 → i+j.val ≤ d) ∧
      (fun j : Fin k => ∑ i ∈ range N, if i+j.val = d then w i j else 0) ≠ 0 := by
  let s := {d ∈ range (N+k) | ∃ i < N, ∃ j : Fin k, i+j.val = d ∧ w i j ≠ 0}
  have mem (i : ℕ) (hi : i < N) (j : Fin k) (he : w i j ≠ 0) : i+j.val ∈ s :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), i, hi, j, rfl, he⟩
  obtain ⟨i,hi,j,he⟩ := hne
  have hs : s.Nonempty := ⟨_,mem i hi j he⟩
  refine ⟨s.max' hs, fun u hu v hv => le_max' _ _ (mem u hu v hv), ?_⟩
  obtain ⟨u,hu,v,hv,hn⟩ := (mem_filter.mp (max'_mem s hs)).2
  intro h
  have e := congrFun h v
  dsimp only [Pi.zero_apply] at e
  rw [sum_eq_single_of_mem u (mem_range.mpr hu) (fun r _ hr => if_neg (by omega)), if_pos hv] at e
  exact hn e

private lemma top_bound {k N A : ℕ} (w : ℕ → Fin k → ℤ)
    (hb : ∀ i < N, ∀ j, |w i j| ≤ (A:ℤ)) (d : ℕ) (j : Fin k) :
    |∑ i ∈ range N, if i+j.val = d then w i j else 0| ≤ (↑(N*A):ℤ) := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _ ∈ range N, (A:ℤ) := by
      apply sum_le_sum
      intro i hi
      split
      · exact hb i (mem_range.mp hi) j
      · simp
    _ = _ := by simp

private lemma value_error {k N x y A : ℕ} {a : ℝ} (hx : 1 ≤ x)
    (hy : |(y:ℝ)/x| ≤ 2) (ha : |a| ≤ 2) (h : x * |(y:ℝ)/x-a| ≤ k)
    (w : ℕ → Fin k → ℤ) (hb : ∀ i < N, ∀ j, |w i j| ≤ (A:ℤ))
    (d : ℕ) (hd : ∀ i < N, ∀ j : Fin k, w i j ≠ 0 → i+j.val ≤ d) :
    |x * ((value w N x y : ℝ) - x^d * form
      (fun j : Fin k => ∑ i ∈ range N, if i+j.val = d then w i j else 0) a)| ≤
      (size k N A : ℝ) * ((k:ℝ)^2+1) * x^d := by
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hl (i) (hi : i ∈ range N) (j : Fin k) := term_error hx' hy ha h i d j (w i j)
    (hb i (mem_range.mp hi) j) (hd i (mem_range.mp hi) j)
  simp only [mul_div_cancel₀ _ (by positivity : (x:ℝ) ≠ 0)] at hl
  simp only [value, form, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, sum_mul,
    mul_sum, mul_assoc, ← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _ : Fin k, ∑ _ ∈ range N, (A:ℝ) * 2^k * ((k:ℝ)^2+1) * x^d := by
      apply sum_le_sum
      intro j _
      apply le_trans (abs_sum_le_sum_abs _ _)
      apply sum_le_sum
      intro i hi
      simpa only [mul_assoc] using hl i hi j
    _ = _ := by simp [size]; ring

lemma value_ne {k N x y A : ℕ} {a : ℝ} (hk : 3 ≤ k) (ho : Odd k)
    (hN : 0 < N) (hA : 0 < A) (hx : safe k N A < x)
    (hy : |(y:ℝ)/x| ≤ 2) (ha : |a| ≤ 2) (he : a^k = 4)
    (h : x * |(y:ℝ)/x-a| ≤ k) (w : ℕ → Fin k → ℤ)
    (hb : ∀ i < N, ∀ j, |w i j| ≤ (A:ℤ)) (hne : ∃ i < N, ∃ j, w i j ≠ 0) :
    value w N x y ≠ 0 := by
  obtain ⟨d,hd,ht⟩ := top w hne
  let c : Fin k → ℤ := fun j => ∑ i ∈ range N, if i+j.val = d then w i j else 0
  have hx' : 1 ≤ x := by omega
  have hr : 0 < (x:ℝ) := by positivity
  have lower := form_lower hk ho he ha (Nat.mul_pos hN hA) c ht (top_bound w hb d)
  have upper := value_error hx' hy ha h w hb d hd
  intro h0
  rw [h0, Int.cast_zero, zero_sub, mul_neg, abs_neg, abs_mul, abs_mul, abs_of_pos hr,
    abs_of_pos (pow_pos hr d)] at upper
  have hl : (x:ℝ) * x^d ≤ safe k N A * x^d := by
    calc
      _ ≤ (x:ℝ) * x^d * ((formBound k (N*A):ℝ) * |form c a|) :=
        le_mul_of_one_le_right (by positivity) lower
      _ = (formBound k (N*A):ℝ) * (x * (x^d * |form c a|)) := by ring
      _ ≤ (formBound k (N*A):ℝ) * ((size k N A : ℝ) * ((k:ℝ)^2+1) * x^d) :=
        mul_le_mul_of_nonneg_left upper (by positivity)
      _ = _ := by simp only [safe, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one]; ring
  exact (not_le.mpr (by exact_mod_cast hx : (safe k N A : ℝ) < x))
    ((mul_le_mul_iff_left₀ (pow_pos hr d)).mp hl)

lemma value_bound {k N x y A d : ℕ} (hx : 1 ≤ x) (hy : y ≤ 2*x)
    (w : ℕ → Fin k → ℤ) (hb : ∀ i < N, ∀ j, |w i j| ≤ (A:ℤ))
    (hd : ∀ i < N, ∀ j : Fin k, w i j ≠ 0 → i+j.val ≤ d) :
    |value w N x y| ≤ (size k N A : ℤ) * x^d := by
  have hx' : (1:ℤ) ≤ x := by exact_mod_cast hx
  have hy' : (y:ℤ) ≤ 2*x := by exact_mod_cast hy
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _ : Fin k, ∑ _ ∈ range N, (A:ℤ) * 2^k * x^d := by
      apply sum_le_sum
      intro j _
      apply le_trans (abs_sum_le_sum_abs _ _)
      apply sum_le_sum
      intro i hi
      by_cases hz : w i j = 0
      · rw [hz, zero_mul, zero_mul, abs_zero]; positivity
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ (x:ℤ)^i),
        abs_of_nonneg (by positivity : (0:ℤ) ≤ (y:ℤ)^j.val)]
      calc
        _ ≤ (A:ℤ)*x^i*(2*x)^j.val :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hb i (mem_range.mp hi) j) (by positivity))
            (pow_le_pow_left₀ (by positivity) hy' _) (by positivity) (by positivity)
        _ = (A:ℤ)*2^j.val*x^(i+j.val) := by rw [mul_pow,pow_add]; ring
        _ ≤ _ := by
          have h₁ := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) j.isLt.le
          have h₂ := pow_le_pow_right₀ hx' (hd i (mem_range.mp hi) j hz)
          gcongr
    _ = _ := by simp [size]; ring

end Erdos686.OddLength
