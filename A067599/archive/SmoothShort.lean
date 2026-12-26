import SmoothDecode

/-! # A single division covers all suffix widths below a chosen power of ten -/

namespace DecimalFixedPoint.Smooth

variable {x y : Data} {j k n m a b : ℕ}

private theorem zero_step (k n : ℕ) :
    zeros (k+1) n = bif Nat.beq (n%10) 0 then zeros k (n/10) else n := rfl

private theorem restore (h : ¬2 ∣ n) (hu : j ≤ k) :
    zeros k (10^j*n) = n := by
  have hm : n%10 ≠ 0 :=
    fun he => h (dvd_trans (by decide : 2 ∣ 10) (Nat.dvd_of_mod_eq_zero he))
  induction k generalizing j with
  | zero =>
    rw [show j = 0 by omega,pow_zero,one_mul]
    rfl
  | succ k ih =>
    cases j with
    | zero => simp [pow_zero,zero_step,Nat.beq_eq,hm,Bool.cond_eq_ite]
    | succ j =>
      rw [pow_succ',mul_assoc,zero_step,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by decide)]
      exact ih (by omega)

private theorem order (n : ℕ) : ∃ i, powTen n = 10^i := by
  simp only [powTen,Bool.cond_eq_ite,Nat.mul_eq,rawPow]
  split
  · exact ⟨_,(pow_succ' 10 _).symm⟩
  · exact ⟨_,rfl⟩

private theorem div_plus_one (h : m*n = a+b) (hp : 0 < b) (hh : b < m) :
    a/m+1 = n := by
  cases n with
  | zero => rw [mul_zero] at h;omega
  | succ n =>
    rw [mul_add,mul_one] at h
    have h₁ : n*m ≤ a := by rw [mul_comm];omega
    have h₂ : a < (n+1)*m := by rw [mul_comm,mul_add,mul_one];omega
    rw [Nat.div_eq_of_lt_le h₁ h₂]

private theorem unscale (hx : x.v < 10^80) (hs : y.s ≤ x.v)
    (hp : 0 < y.c) (hc : y.c < y.s) (ht : y.s = 10^j)
    (ho : ¬2 ∣ y.v) (he : x.v*y.v = x.c*y.s+y.c)
    (hl : powTen x.v ≤ x.v) (hu : x.v < 10*powTen x.v) :
    zeros 80 (x.c * powTen x.v / x.v + 1) = y.v := by
  obtain ⟨k,hk⟩ := order x.v
  have h₁ : j ≤ k := by
    have h := hs.trans_lt hu
    rw [ht,hk,← pow_succ'] at h
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp h)
  have h₂ : k < 80 := by
    rw [hk] at hl
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp (hl.trans_lt hx)
  have h₃ : 10^(k-j)*y.s = powTen x.v := by
    rw [ht,hk,Nat.pow_sub_mul_pow 10 h₁]
  have h₄ : x.v*(10^(k-j)*y.v) = x.c*powTen x.v + 10^(k-j)*y.c := by
    rw [mul_left_comm,he,mul_add,← h₃,mul_left_comm _ x.c]
  have h₅ : 10^(k-j)*y.c < x.v :=
    (Nat.mul_lt_mul_of_pos_left hc (pow_pos (by decide : 0 < 10) _)).trans_le
      (h₃.le.trans hl)
  rw [div_plus_one h₄ (Nat.mul_pos (pow_pos (by decide) _) hp) h₅]
  exact restore ho (by omega)

theorem short_false (hx : x.v < 10^80) (hy : Chain table y)
    (hs : y.s ≤ x.v) (ho : ¬2 ∣ y.v) (he : x.v*y.v = x.c*y.s+y.c)
    (ha : short x = true) : False := by
  simp only [short,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,
    Nat.ble_eq,Nat.mul_eq,Nat.add_eq,rawDiv] at ha
  obtain ⟨⟨⟨hne,hl⟩,hu⟩,h⟩ := ha
  obtain ⟨_,hc,hz⟩ := hy.positive proper_table
  rcases Nat.eq_zero_or_pos y.c with hb | hb
  · rw [hz hb] at he
    simp only [blank,mul_one,add_zero] at he
    exact hne (Nat.beq_eq.mpr he)
  obtain ⟨j,ht⟩ := hy.ten proper_table
  rw [unscale hx hs hb hc ht ho he hl (lt_of_not_ge (fun h => hu (Nat.ble_eq.mpr h)))] at h
  obtain ⟨hd,hp⟩ := hy.read proper_table ordered_table
  rcases h with h|h
  · exact h hy.smooth
  · rw [hd,hp] at h
    exact h (Nat.beq_eq.mpr he)

end DecimalFixedPoint.Smooth
