import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Necessary conditions for the ratio four in Erdős 686

For two blocks of length k whose products have ratio 4, every prime power
dividing k * choose (n + k) k must divide some difference of entries.
For k ≥ 1024 the first entry of the smaller block exceeds k^3 / 32.
-/

open Finset

namespace Erdos686

private lemma prime_power_in_block {n k p a : ℕ} (hk : 0 < k) (hp : p.Prime)
    (hd : p ^ a ∣ k * (n + k).choose k) :
    ∃ i ∈ Icc 1 k, p ^ a ∣ n + i := by
  have hc := (Nat.choose_pos (Nat.le_add_left k n)).ne'
  have ha := (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hk.ne' hc)).mp hd
  rw [Nat.factorization_mul hk.ne' hc, Finsupp.add_apply,
    Nat.factorization_choose' hp (Nat.lt_succ_self _),
    Nat.factorization_eq_card_pow_dvd_of_lt hp hk
      ((Nat.le_add_left k n).trans_lt (Nat.lt_pow_of_log_lt hp.one_lt (Nat.lt_succ_self _)))] at ha
  have dis : Disjoint {i ∈ Ico 1 (Nat.log p (n + k) + 1) | p ^ i ∣ k}
      {i ∈ Ico 1 (Nat.log p (n + k) + 1) | p ^ i ≤ k % p ^ i + n % p ^ i} := by
    simp +contextual [Finset.disjoint_left, Nat.dvd_iff_mod_eq_zero, Nat.mod_lt _ (pow_pos hp.pos _)]
  rw [← card_union_of_disjoint dis, filter_union_right] at ha
  by_cases hzero : a = 0
  · exact ⟨1, mem_Icc.mpr ⟨le_rfl, hk⟩, by simp [hzero]⟩
  by_contra h
  have hs : {i ∈ Ico 1 (Nat.log p (n + k) + 1) |
      p ^ i ∣ k ∨ p ^ i ≤ k % p ^ i + n % p ^ i} ⊆ Ico 1 a := by
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    refine mem_Ico.mpr ⟨(mem_Ico.mp hi).1, ?_⟩
    by_contra! hia
    apply h
    have hn := Nat.mod_lt n (pow_pos hp.pos i)
    refine ⟨p^i - n % p^i, mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
    · rcases he with he | he
      · exact (Nat.sub_le _ _).trans (Nat.le_of_dvd hk he)
      · have := Nat.mod_le k (p^i)
        omega
    · apply dvd_trans (pow_dvd_pow p hia)
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, Nat.add_sub_of_le hn.le,
        Nat.mod_self]
  have := card_le_card hs
  rw [Nat.card_Ico] at this
  omega

private lemma mul_choose_dvd {i k : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    i * k.choose i ∣ Nat.lcmUpto k := by
  apply (Nat.factorization_prime_le_iff_dvd
    (Nat.mul_ne_zero hi.ne' (Nat.choose_pos hik).ne') (Nat.lcmUpto_ne_zero k)).mp
  intro p hp
  apply (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero k)).mp
  have hd := Nat.ordProj_dvd (i * k.choose i) p
  obtain ⟨j, hj, hdj⟩ := prime_power_in_block (n := k - i) hi hp (by rwa [Nat.sub_add_cancel hik])
  exact hdj.trans (Finset.dvd_lcm (f := id) (mem_Icc.mpr (by
    obtain ⟨_, _⟩ := mem_Icc.mp hj
    omega)))

private lemma entry_dvd {n k i : ℕ} (hi : i ∈ Icc 1 k) :
    n + i ∣ Nat.lcmUpto k * (n + k).choose k := by
  obtain ⟨hi, hik⟩ := mem_Icc.mp hi
  apply dvd_trans _ (Nat.mul_dvd_mul_right (mul_choose_dvd hi hik) ((n + k).choose k))
  rw [mul_comm _ ((n + k).choose k), mul_left_comm _ i, ← Nat.choose_symm hik,
    Nat.choose_mul (Nat.sub_le k i), show n + k - (k - i) = n + i by omega,
    show k - (k - i) = i by omega, mul_left_comm, mul_comm i]
  apply dvd_mul_of_dvd_right
  cases i with
  | zero => omega
  | succ j =>
    rw [← Nat.add_assoc, ← Nat.add_one_mul_choose_eq]
    exact dvd_mul_right _ _

private lemma block_prod (n k : ℕ) :
    ∏ i ∈ Icc 1 k, (n + i) = k.factorial * (n + k).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range,
    ← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range]
  simp [Nat.add_assoc]

/-- Every witness to the ratio-four question satisfies this restriction on its gap. -/
theorem four_gap_dvd {k n m : ℕ} (hk : 2 ≤ k) (hm : m ≥ n + k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m + i)) / (∏ i ∈ Icc 1 k, (n + i))) :
    k * (n + k).choose k ∣ Nat.lcmUpto (2 * k - 1) * (m - n + k - 1).choose (2 * k - 1) := by
  have hpos := Nat.mul_pos (Nat.factorial_pos k) (Nat.choose_pos (Nat.le_add_left k n))
  rw [block_prod, block_prod, eq_div_iff (by positivity)] at h
  have he : 4 * (k.factorial * (n + k).choose k) = k.factorial * (m + k).choose k := by
    exact_mod_cast h
  rw [mul_left_comm] at he
  have hc := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) he
  have hl : 2 * k - 1 ≤ m - n + k - 1 := by omega
  have ht := Nat.mul_ne_zero (Nat.lcmUpto_ne_zero (2 * k - 1)) (Nat.choose_pos hl).ne'
  apply (Nat.factorization_prime_le_iff_dvd (Nat.mul_ne_zero (by omega : k ≠ 0)
    (Nat.choose_pos (Nat.le_add_left k n)).ne') ht).mp
  intro p hp
  apply (hp.pow_dvd_iff_le_factorization ht).mp
  have hd := Nat.ordProj_dvd (k * (n + k).choose k) p
  have hd' := hd.trans (Nat.mul_dvd_mul_left k (show (n + k).choose k ∣ (m + k).choose k from
    ⟨4, by rw [← hc, mul_comm]⟩))
  obtain ⟨i, hi, hi'⟩ := prime_power_in_block (by omega : 0 < k) hp hd
  obtain ⟨j, hj, hj'⟩ := prime_power_in_block (by omega : 0 < k) hp hd'
  apply (Nat.dvd_sub hj' hi').trans
  obtain ⟨_, _⟩ := mem_Icc.mp hi
  obtain ⟨_, _⟩ := mem_Icc.mp hj
  have hgap := entry_dvd (n := m - n - k) (i := k + j - i) (k := 2 * k - 1)
    (mem_Icc.mpr (by omega))
  rwa [show m - n - k + (k + j - i) = m + j - (n + i) by omega,
    show m - n - k + (2 * k - 1) = m - n + k - 1 by omega] at hgap

private lemma lcmUpto_four (j : ℕ) : Nat.lcmUpto j ≤ 4 ^ j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < 2
    · interval_cases j <;> simp [Nat.lcmUpto]
    let t := j / 2
    let u := j - t
    have ht : 0 < t := by unfold t; omega
    have hu : u < j := by unfold u; omega
    have htu : t ≤ u := by unfold u t; omega
    have hsum : u + t = j := by unfold u t; omega
    have hd : Nat.lcmUpto j ∣ Nat.lcmUpto u * j.choose t := by
      apply Finset.lcm_dvd
      intro i hi
      change i ∣ _
      obtain ⟨hi, hij⟩ := mem_Icc.mp hi
      by_cases h : i ≤ u
      · exact dvd_mul_of_dvd_left
          (Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hi, h⟩)) _
      have hl : Nat.lcmUpto t ∣ Nat.lcmUpto u := by
        apply Finset.lcm_dvd
        intro r hr
        exact Finset.dvd_lcm (f := id) ((Icc_subset_Icc le_rfl htu) hr)
      have he := entry_dvd (n := u) (i := i - u) (k := t) (mem_Icc.mpr (by omega))
      rw [Nat.add_sub_of_le (by omega : u ≤ i), hsum] at he
      exact he.trans (Nat.mul_dvd_mul_right hl _)
    have hc : j.choose t ≤ 2 ^ (j - 1) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using Nat.choose_succ_le_two_pow (j - 1) t
    calc
      Nat.lcmUpto j ≤ Nat.lcmUpto u * j.choose t :=
        Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos u) (Nat.choose_pos (by omega))) hd
      _ ≤ 4 ^ u * 2 ^ (j - 1) := Nat.mul_le_mul (ih u hu) hc
      _ ≤ 4 ^ j := by
        rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_add, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by unfold u t; omega)

-- Pair entries equidistant from the middle of the interval of differences.
private lemma middle_choose_bound {k d : ℕ} (hk : 2 ≤ k) (hd : k ≤ d) :
    (2 * k - 1).factorial * (d + k - 1).choose (2 * k - 1) ≤ d ^ (2 * k - 1) := by
  rw [show d + k - 1 = d - k + (2 * k - 1) by omega,
    ← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  let f (i : ℕ) := d - k + 1 + i
  let t := 2 * k - 1
  change ∏ i ∈ range t, f i ≤ d ^ t
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
  rw [sq (∏ i ∈ range t, f i), ← prod_range_reflect f t]
  conv_lhs => rhs; rw [prod_range_reflect]
  rw [← prod_mul_distrib, ← pow_mul, mul_comm t, pow_mul]
  calc
    _ ≤ ∏ _i ∈ range t, d ^ 2 := by
      apply prod_le_prod'
      intro i hi
      have hi := mem_range.mp hi
      have he : f (t - 1 - i) + f i = 2 * d := by unfold f t at *; omega
      nlinarith [sq_nonneg ((f (t - 1 - i) : ℤ) - f i)]
    _ = _ := by rw [prod_const, card_range]

private lemma gap_size {k n d : ℕ} (hk : 2 ≤ k) (hd : k ≤ d)
    (h : k * (n + k).choose k ∣ Nat.lcmUpto (2 * k - 1) * (d + k - 1).choose (2 * k - 1)) :
    k * (n + 1) ≤ 16 * d ^ 2 := by
  have he := Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos (2 * k - 1))
    (Nat.choose_pos (by omega))) h
  have hl : Nat.lcmUpto (2 * k - 1) ≤ 16 ^ k := by
    refine (lcmUpto_four _).trans ?_
    rw [show 16 = 4 ^ 2 from rfl, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hfact : k.factorial = k * (k - 1).factorial := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using Nat.factorial_succ (k - 1)
  have hpow := Nat.pow_succ_le_ascFactorial (n + 1) k
  rw [Nat.ascFactorial_eq_factorial_mul_choose, hfact] at hpow
  have hf := Nat.pow_succ_le_ascFactorial k k
  have hs : (k - 1).factorial * k ^ k ≤ (2 * k - 1).factorial := by
    rw [two_mul, ← Nat.factorial_mul_ascFactorial' k k (by omega)]
    exact Nat.mul_le_mul_left _ hf
  apply le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (Nat.zero_le _)
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (k - 1))
  calc
    (k - 1).factorial * (k * (n + 1)) ^ k
        = ((k - 1).factorial * k ^ k) * (n + 1) ^ k := by rw [mul_pow, mul_assoc]
    _ ≤ (2 * k - 1).factorial * (k * (k - 1).factorial * (n + k).choose k) :=
        Nat.mul_le_mul hs hpow
    _ = (k - 1).factorial * ((2 * k - 1).factorial * (k * (n + k).choose k)) := by ring
    _ ≤ (k - 1).factorial * ((2 * k - 1).factorial *
        (Nat.lcmUpto (2 * k - 1) * (d + k - 1).choose (2 * k - 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)
    _ = (k - 1).factorial * (Nat.lcmUpto (2 * k - 1) *
        ((2 * k - 1).factorial * (d + k - 1).choose (2 * k - 1))) := by ring
    _ ≤ (k - 1).factorial * (16 ^ k * d ^ (2 * k - 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hl (middle_choose_bound hk hd))
    _ ≤ (k - 1).factorial * (16 * d ^ 2) ^ k := by
      rw [mul_pow, ← pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by omega) (by omega)))

-- Six terms of the binomial expansion suffice to rule out z ≥ 7/(5k).
private lemma growth {k : ℕ} (hk : 1024 ≤ k) {z : ℚ} (hz : 0 ≤ z)
    (h : (z + 1) ^ k ≤ 4) : 5 * k * z < 7 := by
  by_contra! he
  have ht (i : ℕ) (hi : i ∈ range 6) :
      (139 / 100 : ℚ) ^ i / i.factorial ≤ z ^ i * 1 ^ (k - i) * ↑(k.choose i) := by
    have hi := mem_range.mp hi
    have hx : (139 / 100 : ℚ) ≤ z * ↑(k + 1 - i) := by
      have hu : (1024 : ℚ) ≤ k := by exact_mod_cast hk
      have hw : (k : ℚ) ≤ ↑(k + 1 - i) + (4 : ℚ) := by exact_mod_cast (by omega : k ≤ k + 1 - i + 4)
      have hv : (k : ℚ) * 139 ≤ ↑(k + 1 - i) * (140 : ℚ) := by linarith
      apply le_of_mul_le_mul_left _ (show (0 : ℚ) < k by linarith)
      nlinarith [mul_le_mul_of_nonneg_right he (show (0 : ℚ) ≤ ↑(k + 1 - i) by positivity)]
    rw [one_pow, mul_one]
    calc
      _ ≤ (z * ↑(k + 1 - i)) ^ i / ↑i.factorial := by gcongr
      _ = z ^ i * (↑(k + 1 - i) ^ i / ↑i.factorial) := by rw [mul_pow, mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.pow_le_choose _ _) (pow_nonneg hz i)
  have hf : (4 : ℚ) < ∑ i ∈ range 6, (139 / 100 : ℚ) ^ i / i.factorial := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [add_pow] at h
  exact hf.not_ge ((sum_le_sum ht).trans
    ((sum_le_sum_of_subset_of_nonneg (range_mono (by omega : 6 ≤ k + 1))
      (fun _ _ _ => by positivity)).trans h))

private lemma ratio_lower {k n m : ℕ} (hk : 1024 ≤ k) (hm : n + k ≤ m)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m + i)) / (∏ i ∈ Icc 1 k, (n + i))) :
    17 * k * (m - n) < 24 * (n + 1) := by
  let z : ℚ := ↑(m - n) / ↑(n + k)
  have hb (i : ℕ) (hi : i ∈ Icc 1 k) : (z + 1) * ↑(n + i) ≤ (↑(m + i) : ℚ) := by
    obtain ⟨hi, hik⟩ := mem_Icc.mp hi
    rw [show m + i = (m - n) + (n + i) by omega, Nat.cast_add (m - n) (n + i), add_mul, one_mul]
    apply add_le_add_left
    dsimp [z]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < (↑(n + k) : ℚ))).mpr
    gcongr
  have hp : (0 : ℚ) < ∏ i ∈ Icc 1 k, (↑(n + i) : ℚ) := by
    apply prod_pos
    intro i hi
    obtain ⟨_, _⟩ := mem_Icc.mp hi
    positivity
  have hz : 0 ≤ z := by unfold z; positivity
  have he : (z + 1) ^ k ≤ 4 := by
    rw [h, le_div_iff₀ (by push_cast; simpa only [Nat.cast_add] using hp)]
    rw [Nat.cast_prod, Nat.cast_prod]
    have := prod_le_prod (fun i _ => by positivity) hb
    rw [prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel] at this
    exact this
  have hr := growth hk hz he
  dsimp [z] at hr
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (↑(n + k) : ℚ))] at hr
  have hu : 5 * k * (m - n) < 7 * (n + k) := by exact_mod_cast hr
  nlinarith [Nat.mul_le_mul_left k (show 1024 ≤ m - n by omega)]

/-- A lower bound on the first entry, uniform in the length of the blocks. -/
theorem four_cubic {k n m : ℕ} (hk : 1024 ≤ k) (hm : m ≥ n + k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m + i)) / (∏ i ∈ Icc 1 k, (n + i))) :
    k ^ 3 < 32 * (n + 1) := by
  have hsize := gap_size (k := k) (n := n) (d := m - n)
    (by omega) (by omega) (four_gap_dvd (by omega) hm h)
  have hbound := ratio_lower hk hm h
  have hsq := Nat.pow_lt_pow_left hbound (by decide : 2 ≠ 0)
  apply Nat.lt_of_mul_lt_mul_right (a := n + 1)
  nlinarith [Nat.mul_le_mul_left (k ^ 2) hsize, Nat.zero_le (k ^ 3 * (n + 1))]

/-- At these lengths the first entry must exceed 2^64. -/
theorem four_large_length {k n m : ℕ} (hk : 2 ^ 23 ≤ k) (hm : m ≥ n + k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m + i)) / (∏ i ∈ Icc 1 k, (n + i))) :
    2 ^ 64 ≤ n := by
  have hc := four_cubic (k := k) (n := n) (m := m) (by omega) hm h
  have := Nat.pow_le_pow_left hk 3
  omega

end Erdos686
