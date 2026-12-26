import UniformScan
import Weight
import Mathlib.Tactic.Ring

/-! # Correctness of the terminal integer equation tests -/

namespace DecimalFixedPoint.Uniform

variable {m z b e q p a w l h i : ℕ}

theorem rawDiv {x y : ℕ} : Nat.div x y = x/y := rfl
theorem rawMod {x y : ℕ} : Nat.mod x y = x%y := rfl

theorem shift_mono (h : p ≤ q) :
    (Nat.digits 10 p).length ≤ (Nat.digits 10 q).length := by
  exact (Nat.digits_length_le_iff (b := 10) (by decide) p).mpr
    (h.trans_lt (by exact lt_shift q))

theorem scale_eq (hp : 0 < p) (hl : p < 10000000) : scale p = shift p := by
  have digits (k : ℕ) (h₀ : 10^k ≤ p) (h₁ : p < 10^(k+1)) : shift p = 10^(k+1) := by
    have ht := (Nat.lt_digits_length_iff (b := 10) (k := k) (by decide) p).mpr h₀
    have hu := (Nat.digits_length_le_iff (b := 10) (k := k+1) (by decide) p).mpr h₁
    rw [shift,show (Nat.digits 10 p).length = k+1 by omega]
  simp only [scale,Bool.cond_eq_ite,Nat.ble_eq]
  symm
  split
  · exact digits 0 hp (by omega)
  split
  · exact digits 1 (by omega) (by omega)
  split
  · exact digits 2 (by omega) (by omega)
  split
  · exact digits 3 (by omega) (by omega)
  split
  · exact digits 4 (by omega) (by omega)
  split
  · exact digits 5 (by omega) (by omega)
  · exact digits 6 (by omega) hl

theorem pad_eq (he : 1 ≤ e) (he' : e ≤ 60) : pad e = shift e := by
  rw [← scale_eq he (by omega)]
  simp only [scale,pad,Bool.cond_eq_ite,Nat.ble_eq,if_pos (by omega : e ≤ 99)]

theorem ten_le (hp : 0 < p) : 10 ≤ shift p := by
  have hd : 1 ≤ (Nat.digits 10 p).length :=
    (Nat.lt_digits_length_iff (b := 10) (k := 0) (by decide) p).mpr hp
  exact Nat.pow_le_pow_right (by decide : 0 < 10) hd

private theorem below {x : ℕ} (hz : 0 < z) (hb : 1 ≤ b)
    (he : m*q^b = z+e*q) (hx : x < q) : m*x^b < z+e*x := by
  obtain _ | b := b
  · omega
  rw [pow_succ,← mul_assoc] at he ⊢
  apply Nat.lt_of_mul_lt_mul_right (a := q)
  calc
    _ = (m*x^b)*q*x := by ring
    _ ≤ (m*q^b)*q*x :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m
        (Nat.pow_le_pow_left hx.le _)))
    _ = (z+e*q)*x := by rw [he]
    _ = z*x+e*x*q := by ring
    _ < z*q+e*x*q := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hx hz) _
    _ = _ := by ring

private theorem above {x : ℕ} (hz : 0 < z) (hb : 1 ≤ b)
    (he : m*q^b = z+e*q) (hx : q < x) : z+e*x < m*x^b := by
  obtain _ | b := b
  · omega
  rw [pow_succ,← mul_assoc] at he ⊢
  apply Nat.lt_of_mul_lt_mul_right (a := q)
  calc
    _ = z*q+e*q*x := by ring
    _ < z*x+e*q*x := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hx hz) _
    _ = (z+e*q)*x := by ring
    _ = (m*q^b)*q*x := by rw [he]
    _ ≤ (m*x^b)*q*x :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m
        (Nat.pow_le_pow_left hx.le _)))
    _ = _ := by ring

local infixl:65 " +ₙ " => Nat.add
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " /ₙ " => Nat.div

private theorem seek_step (m z b e k l h : ℕ) :
    seek m z b e (k+1) l h =
    bif Nat.ble h l then true else
      let u := (l +ₙ h) /ₙ 2
      let left := m *ₙ Nat.pow u b
      let right := z +ₙ e *ₙ u
      bif Nat.beq left right then Nat.ble 4 u && Nat.beq (u %ₙ 3) 0
      else bif Nat.ble left right then seek m z b e k (u +ₙ 1) h
      else seek m z b e k l u := rfl

private theorem widths_step (w e : ℕ) (test : ℕ → Bool) (i q : ℕ) :
    widths w e test (i+1) q =
    bif Nat.ble (q *ₙ e) w then test q && widths w e test i (q *ₙ 10) else true := rfl

private theorem seek_false (hz : 0 < z) (hb : 1 ≤ b) (hq : q.Prime)
    (he : m*q^b = z+e*q) (h₁ : l ≤ q) (h₂ : q < h) :
    seek m z b e i l h = false := by
  induction i generalizing l h with
  | zero => rfl
  | succ i ih =>
    simp only [seek_step,Nat.mul_eq,Nat.add_eq,Nat.pow_eq,rawDiv,rawMod,Bool.cond_eq_ite,Nat.ble_eq,Nat.beq_eq,if_neg (by omega : ¬ h ≤ l)]
    rcases lt_trichotomy ((l+h)/2) q with hlt | heq | hgt
    · have ht := below hz hb he hlt
      rw [if_neg ht.ne,if_pos ht.le]
      exact ih (by omega) h₂
    · rw [heq,if_pos he]
      by_cases hd : q < 4
      · apply Bool.eq_false_iff.mpr
        simp [Nat.ble_eq,hd.not_ge]
      have ht : q%3 ≠ 0 := by
        intro hf
        have := hq.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hf)
        omega
      apply Bool.eq_false_iff.mpr
      simp [Nat.beq_eq,ht]
    · have ht := above hz hb he hgt
      rw [if_neg ht.ne',if_neg ht.not_ge]
      exact ih h₁ hgt

theorem end_lt (a q b : ℕ) :
    (a*shift q+q)*shift b+b < (a+1)*shift q*shift b := by
  have h := Nat.mul_le_mul_right (shift b) (show a*shift q+q+1 ≤ (a+1)*shift q by
    rw [Nat.succ_mul]
    have := lt_shift q
    omega)
  rw [Nat.succ_mul] at h
  have := lt_shift b
  omega

theorem interval_false (hpq : p < q) (hq : q.Prime) (hb : 1 ≤ b)
    (he : m*q^b = (a*shift q+q)*shift b+b) :
    interval m a p b (shift b) (shift q) = false := by
  let l := if p ≤ shift q/10 then shift q/10 else p+1
  have hl : l ≤ q := by
    have := shift_le hq.pos
    unfold l
    split <;> omega
  have hu := lt_shift q
  have ht := Nat.mul_le_mul_left m (Nat.pow_le_pow_left hl b)
  have hlow : ¬a*shift q*shift b+shift q*shift b ≤ m*l^b := by
    have hv := end_lt a q b
    rw [Nat.succ_mul,add_mul _ (shift q)] at hv
    omega
  have hhigh : ¬m*shift q^b ≤ a*shift q*shift b := by
    have hv := Nat.mul_le_mul_left m (Nat.pow_le_pow_left hu.le b)
    rw [add_mul] at he
    omega
  have he' : m*q^b = a*shift q*shift b+b + shift b*q := by
    rw [he,add_mul,mul_comm q]
    omega
  apply Bool.eq_false_iff.mpr
  simp only [interval,Bool.cond_eq_ite,Nat.ble_eq,Nat.mul_eq,Nat.add_eq,Nat.pow_eq,rawDiv,
    ne_eq,Bool.or_eq_true]
  rintro ((hf | hf) | hf)
  · exact hlow hf
  · exact hhigh hf
  · exact Bool.false_ne_true ((seek_false (i := 64) (by omega) hb hq he' hl hu).symm.trans hf)

private theorem widths_aux {g : ℕ → Bool} {k j P : ℕ} (hk : j < k)
    (hw : P*10^j*e ≤ w) (hf : g (P*10^j) = false) : widths w e g k P = false := by
  induction k generalizing P j with
  | zero => omega
  | succ k ih =>
    have hv := Nat.mul_le_mul_right e (Nat.le_mul_of_pos_right P
      (by positivity : 0 < 10^j))
    simp only [widths_step,Bool.cond_eq_ite,Nat.ble_eq,Nat.mul_eq,if_pos (hv.trans hw)]
    cases j with
    | zero =>
      rw [pow_zero,mul_one] at hf
      simp [hf]
    | succ j =>
      rw [pow_succ',← mul_assoc] at hw hf
      rw [ih (Nat.lt_of_succ_lt_succ hk) hw hf,Bool.and_false]

theorem widths_false {g : ℕ → Bool} (hpq : p ≤ q) (hq : q < 10^16)
    (hw : shift q*e ≤ w) (hf : g (shift q) = false) (hp : 0 < p) :
    widths w e g 16 (shift p) = false := by
  have hm := shift_mono hpq
  let j := (Nat.digits 10 q).length-(Nat.digits 10 p).length
  have hu := (Nat.digits_length_le_iff (b := 10) (k := 16) (by decide) q).mpr hq
  have hl := (Nat.lt_digits_length_iff (b := 10) (k := 0) (by decide) p).mpr hp
  have heq : shift q = shift p*10^j := by
    rw [shift,shift,← pow_add,show (Nat.digits 10 p).length+j = (Nat.digits 10 q).length by
      unfold j; omega]
  rw [heq] at hw hf
  exact widths_aux (by unfold j; omega) hw hf

theorem bound_single (hq : q.Prime) (he : m*q=(a*shift q+q)*10+1) :
    10*a+10 < m ∧ m ≤ 100*a+10 ∧ (m-10)*q=10*a*shift q+1 := by
  have hm : (m-10)*q=10*a*shift q+1 := by
    rw [Nat.sub_mul,he]
    have hh : (a*shift q+q)*10=10*a*shift q+10*q := by ring
    omega
  have h₀ := Nat.mul_le_mul_left (10*a) (lt_shift q).le
  have h₁ := Nat.mul_le_mul_left (10*a) (shift_le hq.pos)
  have h₂ : 10*a*(10*q) = 100*a*q := by ring
  have h₃ := hq.two_le
  refine ⟨?_,?_,hm⟩
  · by_contra! h
    have := Nat.mul_le_mul_right q (show m-10 ≤ 10*a by omega)
    omega
  · by_contra! h
    have := Nat.mul_le_mul_right q (show 100*a+1 ≤ m-10 by omega)
    rw [Nat.add_mul,one_mul] at this
    omega

theorem once_false (hp : 0 < p) (hpq : p < q) (hq : q.Prime) (hb : q < 10^16)
    (hw : shift q*10 ≤ w) (he : m*q=(a*shift q+q)*10+1) :
    once m a w (shift p) = false := by
  obtain ⟨h₀,h₁,hm⟩ := bound_single hq he
  simp only [once,Bool.cond_eq_ite,Bool.and_eq_true,Nat.ble_eq,Nat.add_eq,Nat.mul_eq,
    if_pos (And.intro (show 10*a+11 ≤ m by omega) h₁)]
  apply widths_false hpq.le hb hw _ hp
  simp only [rawMod,Nat.sub_eq,← hm,Nat.mul_mod_right]
  rfl

end DecimalFixedPoint.Uniform
