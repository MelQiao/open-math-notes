import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Bounds

/-!
# A short interval for the centers in Erdős 686, ratio four

Apply the arithmetic-geometric mean inequality to the ratios of paired
entries, then to their reciprocals. The two estimates bound the error
in approximating the positive kth root of four by the ratio of the centers.
-/

open Finset

namespace Erdos686

private lemma mean_bound {k : ℕ} {a : ℝ} {f : ℕ → ℝ} (ha : 0 < a)
    (hp : ∀ i ∈ range k, 0 < f i) (he : ∏ i ∈ range k, f i = a ^ k) :
    (k : ℝ) * a ≤ ∑ i ∈ range k, f i := by
  have hl (i : ℕ) (hi : i ∈ range k) := Real.log_le_sub_one_of_pos (div_pos (hp i hi) ha)
  have ht := sum_le_sum hl
  rw [← Real.log_prod (fun i hi => (div_pos (hp i hi) ha).ne'), prod_div_distrib,
    prod_const, card_range, he, div_self (pow_ne_zero _ ha.ne'), Real.log_one, sum_sub_distrib,
    ← sum_div, sum_const, card_range, nsmul_eq_mul, mul_one, sub_nonneg,
    le_div_iff₀ ha] at ht
  exact ht

private lemma offset_sum (k : ℕ) :
    ∑ i ∈ range k, (2 * (i : ℝ) + 1 - k) ^ 2 = 2 * k * (((k : ℝ) ^ 2 - 1) / 6) := by
  let f (i : ℕ) := ((2 * (i : ℝ) - k) ^ 3 - 2 * i) / 6
  calc
    _ = ∑ i ∈ range k, (f (i + 1) - f i) := by
      apply sum_congr rfl
      intro i _
      dsimp [f]
      push_cast
      ring
    _ = _ := by rw [sum_range_sub]; dsimp [f]; push_cast; ring

private lemma paired_prod (n k : ℕ) :
    ∏ i ∈ range k, ((2 * (n : ℝ) + k + 1) ^ 2 - (2 * (i : ℝ) + 1 - k) ^ 2) =
      4 ^ k * ((↑(∏ i ∈ Icc 1 k, (n + i)) : ℝ) ^ 2) := by
  let f (i : ℕ) : ℝ := n + (1 + (i : ℝ))
  have hx : (↑(∏ i ∈ Icc 1 k, (n + i)) : ℝ) = ∏ i ∈ range k, f i := by
    rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, Nat.add_sub_cancel, Nat.cast_prod]
    apply prod_congr rfl
    intro i _
    dsimp [f]
    push_cast
    rfl
  rw [hx, sq (∏ i ∈ range k, f i), ← prod_range_reflect f k]
  conv_rhs => rhs; lhs; rw [prod_range_reflect]
  rw [← prod_mul_distrib, ← card_range k, ← prod_const]
  simp only [card_range]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hi := mem_range.mp hi
  dsimp [f]
  rw [Nat.cast_sub (by omega : i ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k)]
  push_cast
  ring

private lemma upper_pair {v r B z : ℝ} (hr : 1 < r) (hz : 0 ≤ z) (hB : z ≤ B) (hv : B < v) :
    (v - B) * ((r ^ 2 * v - z) / (v - z) - r ^ 2) ≤ (r ^ 2 - 1) * z := by
  have hp : 0 < v - z := by linarith
  have he : (r ^ 2 * v - z) / (v - z) - r ^ 2 = (r ^ 2 - 1) * z / (v - z) := by
    field_simp
    ring
  rw [he, ← mul_div_assoc, div_le_iff₀ hp, mul_comm (v - B)]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by nlinarith) hz)

private lemma lower_pair {v r z : ℝ} (hr : 1 < r) (hz : 0 ≤ z) (hv : z < v) :
    (r ^ 2 - 1) * z ≤
      r ^ 2 * v * (1 - r ^ 2 * ((r ^ 2 * v - z) / (v - z))⁻¹) := by
  have hr' : 1 < r ^ 2 := by nlinarith
  have hp : 0 < r ^ 2 * v - z := by nlinarith
  have he : 1 - r ^ 2 * ((r ^ 2 * v - z) / (v - z))⁻¹ =
      (r ^ 2 - 1) * z / (r ^ 2 * v - z) := by
    rw [inv_div]
    field_simp
    ring
  rw [he, ← mul_div_assoc, le_div_iff₀ hp, mul_comm (r ^ 2 * v)]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hz)

private lemma mean_sandwich {k : ℕ} {v B T r a : ℝ} {z : ℕ → ℝ}
    (hk : 0 < k) (hv : B < v) (hB : 0 ≤ B) (hr : 1 < r) (ha : 0 < a)
    (hz : ∀ i ∈ range k, 0 ≤ z i ∧ z i ≤ B)
    (hs : ∑ i ∈ range k, z i = 2 * k * T)
    (he : ∏ i ∈ range k, (r ^ 2 * v - z i) / (v - z i) = (a ^ 2) ^ k) :
    (v - B) * (a ^ 2 - r ^ 2) ≤ 2 * T * (r ^ 2 - 1) ∧
    2 * T * (r ^ 2 - 1) * a ^ 2 ≤ r ^ 2 * v * (a ^ 2 - r ^ 2) := by
  let f (i : ℕ) := (r ^ 2 * v - z i) / (v - z i)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hr' : 1 < r ^ 2 := by nlinarith
  have hp (i : ℕ) (hi : i ∈ range k) : 0 < f i := by
    have h := (hz i hi).2.trans_lt hv
    exact div_pos (by nlinarith) (by linarith)
  constructor
  · have h := mean_bound (by positivity : 0 < a ^ 2) hp he
    have hu (i : ℕ) (hi : i ∈ range k) :
        (v - B) * (f i - r ^ 2) ≤ (r ^ 2 - 1) * z i :=
      upper_pair hr (hz i hi).1 (hz i hi).2 hv
    have hh := sum_le_sum hu
    rw [← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hs] at hh
    apply le_of_mul_le_mul_left _ hk'
    calc
      _ = (v - B) * (k * a ^ 2 - k * r ^ 2) := by ring
      _ ≤ (v - B) * (∑ i ∈ range k, f i - k * r ^ 2) :=
        mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl) (by linarith)
      _ ≤ _ := hh.trans_eq (by ring)
  · have hi : ∏ i ∈ range k, (f i)⁻¹ = ((a ^ 2)⁻¹) ^ k := by
      rw [prod_inv_distrib, inv_pow, show ∏ i ∈ range k, f i = (a ^ 2) ^ k from he]
    have h := mean_bound (show 0 < (a ^ 2)⁻¹ by positivity)
      (fun i hi => inv_pos.mpr (hp i hi)) hi
    have hl (i : ℕ) (hi : i ∈ range k) :
        (r ^ 2 - 1) * z i ≤ r ^ 2 * v * (1 - r ^ 2 * (f i)⁻¹) :=
      lower_pair hr (hz i hi).1 ((hz i hi).2.trans_lt hv)
    have hh := sum_le_sum hl
    rw [← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      mul_one, ← mul_sum, hs] at hh
    have hh' : (r ^ 2 - 1) * (2 * k * T) ≤
        r ^ 2 * v * (k - r ^ 2 * (k * (a ^ 2)⁻¹)) :=
      hh.trans (mul_le_mul_of_nonneg_left
        (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left h (sq_nonneg r)))
        (mul_nonneg (sq_nonneg r) (by linarith)))
    apply le_of_mul_le_mul_left _ hk'
    calc
      _ = (r ^ 2 - 1) * (2 * k * T) * a ^ 2 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hh' (sq_nonneg a)).trans_eq (by field_simp)

private lemma sandwich_error {v B T r a : ℝ} (hv : 0 < v) (hB : B < v)
    (hT : 0 < T) (hr : 1 < r) (ha : 0 < a)
    (hu : (v - B) * (a ^ 2 - r ^ 2) ≤ 2 * T * (r ^ 2 - 1))
    (hl : 2 * T * (r ^ 2 - 1) * a ^ 2 ≤ r ^ 2 * v * (a ^ 2 - r ^ 2)) :
    r < a ∧ T * (r - 1/r) ≤ v * (a - r) ∧
      (v - B) * (a - r) ≤ T * (r - 1/r) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r ^ 2 - 1 := by nlinarith
  have hra : r < a := by
    by_contra! hc
    have hneg : a ^ 2 - r ^ 2 ≤ 0 := by nlinarith
    have := hl.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg)
    exact (not_lt_of_ge this) (by positivity)
  have he : T * (r - 1/r) = T * (r ^ 2 - 1) / r := by field_simp
  rw [he]
  refine ⟨hra, (div_le_iff₀ hr0).mpr ?_, (le_div_iff₀ hr0).mpr ?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < 2 * a ^ 2 by positivity)
    calc
      _ = 2 * T * (r ^ 2 - 1) * a ^ 2 := by ring
      _ ≤ _ := hl
      _ = (r * (a + r)) * (v * (a - r) * r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by have := sub_pos.mpr hra; positivity)
  · apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
    calc
      _ = (2 * r) * ((v - B) * (a - r)) := by ring
      _ ≤ (a + r) * ((v - B) * (a - r)) := mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (by linarith) (by linarith))
      _ = (v - B) * (a ^ 2 - r ^ 2) := by ring
      _ ≤ _ := hu.trans_eq (by ring)

private lemma root_upper {k : ℕ} {a : ℝ} (hk : 2 ≤ k) (ha : a ^ k = 4) :
    a ≤ 1 + 2 / k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by linarith
  apply le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity)
  rw [ha, add_comm, add_pow]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : 3 ≤ k + 1))
    (fun _ _ _ => by positivity))
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
  norm_num [Nat.choose_one_right, Nat.cast_choose_two]
  field_simp
  nlinarith

private lemma ratio_interval {k n m : ℕ} (hk : 2 ≤ k) (hm : m ≥ n + k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m + i)) / (∏ i ∈ Icc 1 k, (n + i)))
    {a : ℝ} (ha : 0 < a) (he : a ^ k = 4) :
    let v := 2 * (n : ℝ) + k + 1
    let u := 2 * (m : ℝ) + k + 1
    let T := ((k : ℝ) ^ 2 - 1) / 6
    let B := ((k : ℝ) - 1) ^ 2
    let r := u / v
    1 < r ∧ r < a ∧ T * (r - 1/r) ≤ v ^ 2 * (a - r) ∧
      (v ^ 2 - B) * (a - r) ≤ T * (r - 1/r) := by
  intro v u T B r
  let z (i : ℕ) := (2 * (i : ℝ) + 1 - k) ^ 2
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm' : (n : ℝ) + k ≤ m := by exact_mod_cast hm
  have hv : 0 < v := by unfold v; positivity
  have hr : 1 < r := (one_lt_div hv).mpr (by unfold v u; linarith)
  have hB : B < v ^ 2 := by unfold B v; nlinarith
  have hT : 0 < T := by unfold T; nlinarith
  have hz (i : ℕ) (hi : i ∈ range k) : 0 ≤ z i ∧ z i ≤ B := by
    have hi' : (i : ℝ) + 1 ≤ k := by exact_mod_cast (show i + 1 ≤ k from mem_range.mp hi)
    have hx := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (show 0 ≤ (k : ℝ) - i - 1 by linarith)
    exact ⟨sq_nonneg _, by unfold z B; nlinarith⟩
  have hf : (4 : ℝ) =
      (↑(∏ i ∈ Icc 1 k, (m + i)) : ℝ) / ↑(∏ i ∈ Icc 1 k, (n + i)) := by
    simpa only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_natCast] using congrArg (Rat.cast : ℚ → ℝ) h
  have hrel : r ^ 2 * v ^ 2 = u ^ 2 := by unfold r; rw [div_pow, div_mul_cancel₀ _ (by positivity)]
  have hprod : ∏ i ∈ range k, (r ^ 2 * v ^ 2 - z i) / (v ^ 2 - z i) = (a ^ 2) ^ k := by
    simp_rw [hrel]
    rw [prod_div_distrib, ← pow_mul, mul_comm 2, pow_mul, he, hf, div_pow]
    unfold u v z
    rw [paired_prod, paired_prod, mul_div_mul_left _ _ (by positivity)]
  have hb' : 0 ≤ B := sq_nonneg _
  have hs := mean_sandwich (by omega : 0 < k) hB hb' hr ha hz (offset_sum k) hprod
  exact ⟨hr, sandwich_error (by positivity) hB hT hr ha hs.1 hs.2⟩

private lemma error_bound {v B T r a : ℝ} (hT : 0 < T) (hB : T ≤ B) (hb : B < v)
    (hr : 1 < r) (ha : r < a)
    (hl : T * (r - 1/r) ≤ v * (a - r))
    (hu : (v - B) * (a - r) ≤ T * (r - 1/r)) :
    let C := T * (a - 1/a)
    C * (1 - 2 * B / v) ≤ v * (a - r) ∧ v * (a - r) ≤ C / (1 - B/v) := by
  intro C
  have hv : 0 < v := by linarith
  have hr0 : 0 < r := by linarith
  have ha0 : 0 < a := by linarith
  have ha1 : 1 / a < a := (div_lt_iff₀ ha0).mpr (by nlinarith)
  have hC : 0 < C := mul_pos hT (sub_pos.mpr ha1)
  have ht : T * (r - 1/r) ≤ C :=
    mul_le_mul_of_nonneg_left (sub_le_sub ha.le (one_div_le_one_div_of_le hr0 ha.le)) hT.le
  have hb0 : 0 < B := hT.trans_le hB
  constructor
  · have he : C = T * (r - 1/r) + T * (1 + 1/(a*r)) * (a - r) := by
      unfold C
      field_simp
      ring
    have ht' : T * (1 + 1/(a*r)) ≤ 2 * B := by
      have hx : 1/(a*r) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
      nlinarith
    have hsum : C ≤ (v + 2*B) * (a - r) := by
      have hy := mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr ha.le)
      linarith
    apply le_of_mul_le_mul_left _ (by positivity : 0 < v + 2 * B)
    calc
      _ = C * (v - 4 * B ^ 2 / v) := by field_simp; ring
      _ ≤ C * v := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hC.le
      _ ≤ _ := (mul_le_mul_of_nonneg_right hsum hv.le).trans_eq (by ring)
  · have hp : 0 < 1 - B / v := sub_pos.mpr ((div_lt_one hv).mpr hb)
    rw [le_div_iff₀ hp]
    calc
      _ = (v - B) * (a - r) := by field_simp
      _ ≤ _ := hu.trans ht

/-- The exact two-sided sieve interval at the positive real kth root of four. -/
theorem four_interval {k n m : ℕ} (hk : 2 ≤ k) (hm : m ≥ n + k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m + i)) / (∏ i ∈ Icc 1 k, (n + i))) :
    let v := 2 * (n : ℝ) + k + 1
    let u := 2 * (m : ℝ) + k + 1
    let a := (4 : ℝ) ^ (k : ℝ)⁻¹
    let B := ((k : ℝ) - 1) ^ 2
    let C := ((k : ℝ) ^ 2 - 1) / 6 * (a - 1/a)
    let E := v * (a * v - u)
    1 < u / v ∧ u / v < a ∧ a ≤ 1 + 2 / k ∧
      C * (1 - 2 * B / v ^ 2) ≤ E ∧ E ≤ C / (1 - B / v ^ 2) := by
  intro v u a B C E
  have ha : 0 < a := by unfold a; positivity
  have he : a ^ k = 4 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hv : 0 < v := by unfold v; positivity
  have hB : B < v ^ 2 := by unfold B v; nlinarith
  have hx : E = v ^ 2 * (a - u/v) := by unfold E; field_simp
  rw [hx]
  obtain ⟨hr, hr', hl, hu⟩ := ratio_interval hk hm h ha he
  exact ⟨hr, hr', root_upper hk he, error_bound (T := ((k : ℝ)^2-1)/6)
    (by nlinarith) (by unfold B; nlinarith) hB hr hr' hl hu⟩

/-- A solution lies strictly beyond the elementary square cutoff used by the sieve. -/
theorem four_center {k n m : ℕ} (hk : 2 ≤ k) (hm : m ≥ n + k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m + i)) / (∏ i ∈ Icc 1 k, (n + i))) :
    k ^ 2 < 2*n + k + 1 := by
  obtain ⟨_, hr, ha, _⟩ := four_interval hk hm h
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (n : ℝ) + k ≤ m := by exact_mod_cast hm
  have he := hr.trans_le ha
  have hp : (0 : ℝ) < k := by linarith
  field_simp at he
  have hu : (k : ℝ) ^ 2 < 2*n + k + 1 := by nlinarith [mul_le_mul_of_nonneg_left hm' hp.le]
  exact_mod_cast hu

private lemma constant_bound {a k : ℝ} (hk : 2 ≤ k) (ha : 1 < a) (hu : a ≤ 1 + 2/k) :
    (k ^ 2 - 1) / 6 * (a - 1/a) ≤ 2*k/3 := by
  have hk0 : 0 < k := by linarith
  have ha0 : 0 < a := by linarith
  have he : 2 - a ≤ 1/a := (le_div_iff₀ ha0).mpr (by nlinarith [sq_nonneg (a - 1)])
  have hb : a - 1/a ≤ 4/k := by linarith [show 4/k = 2*(2/k) by ring]
  calc
    _ ≤ (k ^ 2 - 1) / 6 * (4/k) := mul_le_mul_of_nonneg_left hb (by nlinarith)
    _ ≤ _ := by field_simp; linarith

/-- Bounds used for the continued fraction blocks, with no upper bound on the length. -/
theorem four_error {k n m : ℕ} (hk : 2 ≤ k) (hm : m ≥ n + k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m + i)) / (∏ i ∈ Icc 1 k, (n + i))) :
    let v := 2 * (n : ℝ) + k + 1
    let u := 2 * (m : ℝ) + k + 1
    let a := (4 : ℝ) ^ (k : ℝ)⁻¹
    let C := ((k : ℝ) ^ 2 - 1) / 6 * (a - 1/a)
    let E := v * (a * v - u)
    0 < E ∧ E < k ∧ |E - C| ≤ 2 * (k : ℝ) ^ 3 / v ^ 2 := by
  intro v u a C E
  let B := ((k : ℝ) - 1)^2
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hv : 0 < v := by unfold v; positivity
  have hvk : (k : ℝ)^2 < v := by
    unfold v
    exact_mod_cast four_center hk hm h
  have hb0 : 0 ≤ B := sq_nonneg _
  have hb : B ≤ (k : ℝ)^2 := by unfold B; linarith
  have hq : 4 * B < v^2 := by nlinarith
  have hd : 0 < v^2 := by positivity
  obtain ⟨hr, hr', ha, hl, hu⟩ := four_interval hk hm h
  have hc : C ≤ 2 * k / 3 := constant_bound hk' (hr.trans hr') ha
  have he : 0 < E := mul_pos hv (sub_pos.mpr ((div_lt_iff₀ hv).mp hr'))
  change C * (1 - 2 * B / v^2) ≤ E at hl
  change E ≤ C / (1 - B / v^2) at hu
  have hpos : 0 < 1 - B / v^2 := sub_pos.mpr ((div_lt_one hd).mpr (by linarith))
  rw [le_div_iff₀ hpos] at hu
  have hsmall : E < k := by
    have h4 : 3/4 ≤ 1 - B / v^2 := by
      have : B / v^2 ≤ 1/4 := (div_le_iff₀ hd).mpr (by linarith)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h4 he.le]
  refine ⟨he, hsmall, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hc' : C * B ≤ (k : ℝ)^3 := by
      simpa only [pow_succ', mul_assoc, pow_one] using
        (mul_le_mul (by linarith : C ≤ (k : ℝ)) hb hb0 (by linarith))
    field_simp at hl ⊢
    linarith
  · have he' : E * B ≤ (k : ℝ)^3 := by
      simpa only [pow_succ', mul_assoc, pow_one] using
        (mul_le_mul hsmall.le hb hb0 (by linarith))
    field_simp at hu ⊢
    linarith [show 0 < (k : ℝ)^3 by positivity]

end Erdos686
