import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Periods of the first smooth rational slope in a four-prime tail -/

namespace DecimalFixedPoint.BlockPeriod

variable {f k a V C B : ℕ}

private theorem rotate
    (h : (10^f-1) ∣ V*10^k+C) : (10^f-1) ∣ V*10^(k%f)+C := by
  have h0 : 1 ≤ 10^f := Nat.one_le_pow _ _ (by decide)
  have he : 10^f ≡ 1 [MOD 10^f-1] :=
    ((Nat.modEq_iff_dvd' h0).mpr (dvd_refl _)).symm
  have hh : 10^k ≡ 10^(k%f) [MOD 10^f-1] := calc
    10^k = 10^(k%f)*(10^f)^(k/f) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 10^(k%f)*1^(k/f) [MOD 10^f-1] := (he.pow _).mul_left _
    _ = 10^(k%f) := by rw [one_pow, mul_one]
  exact (((hh.mul_left V).add_right C).dvd_iff (dvd_refl _)).mp h

private theorem bound {T L J : ℕ} (hv : V < T)
    (hc : C < T) (h : V*J+C = T*L) : L ≤ J := by
  by_contra! hg
  have h₁ := Nat.mul_le_mul_left T hg
  have h₂ := Nat.mul_le_mul_right J hv.le
  rw [Nat.mul_succ] at h₁
  omega

/-- The shift of the repeating word is constrained as well as its period.
A factor of the slope numerator supported on the decimal base forces the
period to extend past the initial run of nines by that factor's log size. -/
theorem length (hf : 0 < f) (hv : V < 10^f-1) (hc : 0 < C)
    (hs : C * 10^a < 10^f-1) (he : 2 ∣ V)
    (hb : B ∣ V) (ha : B ∣ 10^a)
    (h : (10^f-1) ∣ V * 10^k + C) :
    B * 10^(a + k%f) ≤ 10^f := by
  let j := k%f
  have hj : j < f := Nat.mod_lt _ hf
  have h0 : 0 < 10^j := Nat.pow_pos (by decide)
  have h1 : 0 < 10^a := Nat.pow_pos (by decide)
  have hct : C < 10^f-1 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ h1) hs
  obtain ⟨L,hm⟩ := rotate h
  change V*10^j+C = (10^f-1)*L at hm
  have hl := bound hv hct hm
  have hp : 0 < 10^f := Nat.pow_pos (by decide)
  have hw : V*10^j+(C+L) = 10^f*L := by
    rw [Nat.sub_mul, one_mul] at hm
    have hh := Nat.le_mul_of_pos_left L hp
    omega
  have hdiv (b : ℕ) (hd : b ∣ V) (hf' : b * 10^j ∣ 10^f) :
      b * 10^j ∣ C+L := by
    apply (Nat.dvd_add_iff_right (Nat.mul_dvd_mul_right hd (10^j))).mpr
    rw [hw]
    exact dvd_mul_of_dvd_left hf' _
  have hd : 2 * 10^j ∣ 10^f := by
    apply dvd_trans (Nat.mul_dvd_mul_right (show 2 ∣ 10 by decide) (10^j))
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_dvd_pow _ hj
  have hl' := Nat.le_of_dvd (show 0 < C+L by omega) (hdiv 2 he hd)
  have hjc : 10^j ≤ C := by omega
  have hja : 10^(a+j) < 10^f := by
    rw [add_comm, pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hjc) (by omega)
  have hjf : a+j ≤ f := by
    by_contra! hg
    exact (not_le_of_gt hja) (Nat.pow_le_pow_right (by decide) hg.le)
  have hb' : B * 10^j ∣ 10^f := by
    apply dvd_trans (Nat.mul_dvd_mul_right ha (10^j))
    rw [← pow_add]
    exact Nat.pow_dvd_pow _ hjf
  have hmin := Nat.le_of_dvd (show 0 < C+L by omega) (hdiv B hb hb')
  have hnear : (B-1) * 10^(a+j) < 10^f := by
    rw [add_comm, pow_add, ← mul_assoc]
    have hy : (B-1)*10^j ≤ C := by rw [Nat.sub_mul, one_mul]; omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hy) (by omega)
  obtain ⟨n,hn⟩ := Nat.pow_dvd_pow 10 hjf
  rw [hn,mul_comm] at hnear
  have hbn : B ≤ n := by
    by_contra! hg
    exact (not_le_of_gt hnear) (Nat.mul_le_mul_left _ (by omega))
  rw [hn,mul_comm B]
  exact Nat.mul_le_mul_left _ hbn

set_option exponentiation.threshold 600 in
theorem four (hf : 0 < f) (hv : V < 10^f-1) (hc : 0 < C)
    (hs : C * 10^288 < 10^f-1) (hb : 2^288 * 5^217 ∣ V)
    (h : (10^f-1) ∣ V * 10^k + C) :
    527 + k%f ≤ f := by
  have hmin := length hf hv hc hs (dvd_trans (by decide : 2 ∣ 2^288 * 5^217) hb)
    hb (by decide) h
  by_contra! hh
  have hle : 10^f ≤ 10^(526 + k%f) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hbad := hmin.trans hle
  rw [pow_add,← mul_assoc,pow_add] at hbad
  exact (by decide : ¬ (2^288 * 5^217 * 10^288 ≤ 10^526))
    (Nat.le_of_mul_le_mul_right hbad (Nat.pow_pos (by decide)))

end DecimalFixedPoint.BlockPeriod

