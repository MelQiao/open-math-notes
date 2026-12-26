import UniformRoot

/-! # The possible last exponents and the residue restrictions -/

namespace DecimalFixedPoint.Uniform

variable {m a b w p q e j k : ℕ}

private theorem ten_dvd (hq : 0 < q) : 10 ∣ shift q :=
  pow_one 10 ▸ (pow_dvd_pow 10 (show 1 ≤ (Nat.digits 10 q).length from
    (Nat.lt_digits_length_iff (b := 10) (k := 0) (by decide) q).mpr hq))

private theorem square_mod : ∀ i j : Fin 20,
    (i.val*j.val^2)%20 = (10*j.val+2)%20 → i.val = 8 ∨ i.val = 12 := by
  decide +kernel

private theorem residue_ok (hp : 2 ≤ p) (hpq : p < q) (hq : q.Prime) (hb : 1 ≤ b)
    (he : m*q^b = (a*shift q+q)*shift b+b) : residue m b = true := by
  simp only [residue,Bool.cond_eq_ite,Nat.beq_eq,rawMod]
  split
  · rename_i ht
    subst b
    rw [shift_digit (by decide : 0 < 2) (by decide),add_mul] at he
    have hd : 20 ∣ a*shift q*10 := by
      obtain ⟨v,hv⟩ := ten_dvd hq.pos
      exact ⟨a*v*5,by rw [hv];ring⟩
    have hm : m*q^2 ≡ 10*q+2 [MOD 20] := by
      rw [he,mul_comm q]
      simpa only [zero_add] using
        (((Nat.modEq_zero_iff_dvd.mpr hd).add_right (10*q)).add_right 2)
    have ha := ((Nat.mod_modEq m 20).mul ((Nat.mod_modEq q 20).pow 2)).trans hm
    have ht := ha.trans (((Nat.mod_modEq q 20).symm.mul_left 10).add_right 2)
    simp only [Bool.or_eq_true,Nat.beq_eq]
    exact square_mod ⟨m%20,Nat.mod_lt _ (by decide)⟩ ⟨q%20,Nat.mod_lt _ (by decide)⟩ ht
  · have ho : q ≡ 1 [MOD 2] := hq.eq_two_or_odd.resolve_left (by omega)
    have ht := (ho.pow b).mul_left m
    rw [one_pow,mul_one,he] at ht
    have hd : 2 ∣ (a*shift q+q)*shift b :=
      dvd_mul_of_dvd_right (dvd_trans (by decide : 2 ∣ 10) (ten_dvd hb)) _
    have := ht.symm.trans ((Nat.modEq_zero_iff_dvd.mpr hd).add_right b)
    rw [zero_add] at this
    rw [Nat.beq_eq]
    exact this

private theorem tight (hpq : p < q) (hb : 2 ≤ b) (hh : b ≤ 60)
    (he : m*q^b = (a*shift q+q)*shift b+b) :
    m*p^(b-1) < 10*pad b*(a+1) ∧ m*p < 100*(a+1) := by
  have hq : 0 < q := by omega
  have h : m*q^(b-1) < 10*pad b*(a+1) := by
    rw [pad_eq (by omega) hh]
    apply Nat.lt_of_mul_lt_mul_right (a := q)
    calc
      _ = m*q^b := by rw [mul_assoc m,← pow_succ,Nat.sub_add_cancel (by omega)]
      _ = _ := he
      _ < (a+1)*shift q*shift b := end_lt a q b
      _ ≤ (a+1)*(10*q)*shift b :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (shift_le hq))
      _ = _ := by ring
  refine ⟨(Nat.mul_le_mul_left m (Nat.pow_le_pow_left hpq.le _)).trans_lt h,?_⟩
  simp only [pad,Bool.cond_eq_ite,Nat.ble_eq] at h
  split at h
  · have ht := Nat.mul_le_mul_left m (hpq.le.trans (Nat.le_self_pow (by omega : b-1 ≠ 0) q))
    omega
  · have hs : 10*p ≤ q^(b-1) := by
      by_cases hq' : q = 1
      · rw [show p = 0 by omega,mul_zero]
        exact Nat.zero_le _
      calc
        _ ≤ 2^4*q := Nat.mul_le_mul (by decide) hpq.le
        _ ≤ q^4*q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
        _ = q^5 := (pow_succ q 4).symm
        _ ≤ _ := Nat.pow_le_pow_right hq (by omega)
    have ht := Nat.mul_le_mul_left m hs
    rw [mul_left_comm] at ht
    omega

local infixl:65 " +ₙ " => Nat.add
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " /ₙ " => Nat.div

private theorem repeated_step (m a w p P i b t : ℕ) :
    repeated m a w p P (i+1) b t =
    bif Nat.ble (1000 *ₙ (a +ₙ 1)) t then true else
      let e := pad b
      let good := bif Nat.ble (10 *ₙ e *ₙ (a +ₙ 1)) t then true
        else bif residue m b then widths w e (interval m a p b e) 16 P else true
      good && repeated m a w p P i (b +ₙ 1) (t *ₙ p) := rfl

private theorem descend (hp : 0 < p) (hb : 2 ≤ b) (hh : b ≤ 60)
    (hr : residue m b = true) (ht : m*p^(b-1) < 10*pad b*(a+1))
    (hw : widths w (pad b) (interval m a p b (pad b)) 16 (shift p) = false)
    (h₀ : 2 ≤ j) (hj : j ≤ b) (hk : b < j+k) :
    repeated m a w p (shift p) k j (m*p^(j-1)) = false := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    have h₁ : m*p^(j-1) < 1000*(a+1) := by
      have h₂ := Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp (by omega : j-1 ≤ b-1))
      simp only [pad,Bool.cond_eq_ite] at ht
      split at ht <;> omega
    rw [repeated_step]
    simp only [Nat.mul_eq,Nat.add_eq,Bool.cond_eq_ite,Nat.ble_eq,if_neg h₁.not_ge]
    rcases hj.eq_or_lt with heq | hlt
    · subst j
      rw [if_neg ht.not_ge,if_pos hr,hw,Bool.false_and]
    · have h₂ := ih (j := j+1) (by omega) hlt (by omega)
      rw [mul_assoc m,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ j)]
      rw [Nat.add_sub_cancel] at h₂
      rw [h₂,Bool.and_false]

theorem last_false (hp : 2 ≤ p) (hpq : p < q) (hq : q.Prime) (hu : q < 10^16)
    (hb : 1 ≤ b) (hb' : b ≤ 60) (hw : shift q*shift b ≤ w)
    (he : m*q^b = (a*shift q+q)*shift b+b) :
    last m a w p (shift p) = false := by
  rw [last]
  rcases hb.eq_or_lt with rfl | hb
  · rw [shift_digit (by decide : 0<1) (by decide)] at he hw
    rw [pow_one] at he
    rw [once_false (by omega) hpq hq hu hw he,Bool.false_and]
  · obtain ⟨ht,hs⟩ := tight hpq hb hb' he
    have hx := residue_ok hp hpq hq (by omega) he
    have hv : widths w (pad b) (interval m a p b (pad b)) 16 (shift p) = false := by
      rw [pad_eq (by omega) hb']
      exact widths_false hpq.le hu hw (interval_false hpq hq (by omega) he) (by omega)
    have hr := descend (by omega) hb hb' hx ht hv (j := 2) (k := 59)
      (by decide) hb (by omega)
    rw [show 2-1=1 by decide,pow_one] at hr
    simp only [Bool.cond_eq_ite,Nat.ble_eq,Nat.mul_eq,Nat.add_eq,if_neg hs.not_ge,
      hr,Bool.and_false]

end DecimalFixedPoint.Uniform
