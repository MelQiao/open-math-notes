import PairMarks

/-! # Successive signed remainders of a decimal integer -/

namespace DecimalFixedPoint.Marks

/-- Representative modulo 10^(i+1), using a negative representative at the midpoint. -/
def trunc (p i : ℕ) : ℤ :=
  ((p % 10^(i+1) : ℕ) : ℤ) - if p / 10^i % 10 < 5 then 0 else (10:ℤ)^(i+1)

variable {p i : ℕ}

theorem trunc_bounds (hp : p%10 ≠ 0) (i : ℕ) :
    0 < (trunc p i).natAbs ∧ (trunc p i).natAbs < 10^(i+1) := by
  have h : p % 10^(i+1) ≠ 0 := by
    intro he
    exact hp (Nat.mod_eq_zero_of_dvd ((dvd_pow_self _ (by omega : i+1 ≠ 0)).trans
      (Nat.dvd_of_mod_eq_zero he)))
  have ht := Nat.mod_lt p (show 0 < 10^(i+1) by positivity)
  have hx : (10:ℤ)^(i+1) = ((10^(i+1) : ℕ) : ℤ) := by norm_cast
  unfold trunc
  rw [hx]
  split <;> omega

theorem trunc_congr (p i : ℕ) : trunc p i ≡ (p:ℤ) [ZMOD (10:ℤ)^(i+1)] := by
  rw [Int.modEq_iff_dvd]
  have h : ((p%10^(i+1) : ℕ) : ℤ) + (10:ℤ)^(i+1)*((p / 10^(i+1) : ℕ) : ℤ) = p := by
    exact_mod_cast Nat.mod_add_div p (10^(i+1))
  unfold trunc
  split
  · exact ⟨((p / 10^(i+1) : ℕ) : ℤ),by linarith⟩
  exact ⟨((p / 10^(i+1) : ℕ) : ℤ)+1,by linarith⟩

theorem trunc_done (h : p < 10^i) : trunc p i = p := by
  have ht : p < 10^(i+1) := lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
  simp [trunc,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt ht]

theorem trunc_stable (h : atPos p i = 0) : trunc p (i+1) = trunc p i := by
  have h' : p / 10^i % 100 < 5 ∨ 95 ≤ p / 10^i % 100 := by
    unfold atPos bit at h
    split at h <;> omega
  have he : p % 10^(i+1+1) = p % 10^(i+1) + 10^(i+1) * (p / 10^(i+1) % 10) := by
    rw [pow_succ 10 (i+1),Nat.mod_mul]
  have hd : p / 10^(i+1) = p / 10^i / 10 := by rw [Nat.div_div_eq_div_mul,pow_succ]
  unfold trunc
  rw [he,hd]
  rcases h' with h'|h'
  · rw [if_pos (by omega),if_pos (by omega),show p / 10^i / 10 % 10 = 0 by omega]
    simp
  rw [if_neg (by omega),if_neg (by omega),show p / 10^i / 10 % 10 = 9 by omega]
  push_cast
  ring

theorem sum_atPos (hp : 0 < p) (k : ℕ) :
    ∑ i ∈ Finset.range k, atPos p i ≤ count p + 1 := by
  let d := (Nat.digits 10 p).length
  have hd : 0 < d := (Nat.lt_digits_length_iff (b := 10) (k := 0) (by decide) p).mpr hp
  have hb : ∑ i ∈ Finset.range d, atPos p i ≤ count p + 1 := by
    have he := Finset.sum_range_succ (atPos p) (d-1)
    rw [Nat.sub_add_cancel hd] at he
    rw [he]
    apply Nat.add_le_add_left
    unfold atPos bit
    split <;> omega
  rcases le_total k d with h|h
  · exact (Finset.sum_le_sum_of_subset (Finset.range_mono h)).trans hb
  have he : ∑ i ∈ Finset.range (k-d), atPos p (d+i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hpi : p < 10^(d+i) := (lt_shift p).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [atPos,bit,Nat.div_eq_of_lt hpi]
  rw [← Nat.add_sub_of_le h, Finset.sum_range_add,he,Nat.add_zero]
  exact hb

end DecimalFixedPoint.Marks
