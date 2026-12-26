import NarrowScan
import UniformState

/-! # Why the interval test does not discard a genuine solution -/

namespace DecimalFixedPoint.Narrow

open DecimalFixedPoint.Uniform DecimalFixedPoint.Odd Tail
variable {n N m a w p : ℕ} {l : List ℕ}

private theorem decimal (n : ℕ) (l : List ℕ) : ∃ j, space n l = 10^j := by
  induction l with
  | nil => exact ⟨0,rfl⟩
  | cons p l ih =>
    obtain ⟨j,hj⟩ := ih
    change ∃ t, shift p * shift (n.factorization p) * space n l = 10^t
    unfold shift
    rw [hj,← pow_add,← pow_add]
    exact ⟨_,rfl⟩

theorem aligned {D : ℕ} (h : space n l ≤ 10^D) : space n l ∣ 10^D := by
  obtain ⟨j,hj⟩ := decimal n l
  rw [hj] at h ⊢
  exact pow_dvd_pow 10 ((Nat.pow_le_pow_iff_right (by decide : 1<10)).mp h)

theorem rest (h : space n (p::l) ∣ w) :
    space n l ∣ w/(shift p*shift (n.factorization p)) := by
  obtain ⟨t,ht⟩ := h
  use t
  rw [ht]
  change width n p * space n l * t / width n p = _
  rw [mul_assoc,Nat.mul_div_cancel_left _ (width_pos _ _)]

private theorem gap {m x z w : ℕ} (hm : 0 < m) (hd : m ∣ z)
    (hl : x < z) (hu : z < x+w) : m < w+x%m := by
  have h₁ : m*(x/m) < z := (Nat.mul_div_le x m).trans_lt hl
  obtain ⟨i,hi⟩ := hd
  rw [hi] at h₁ hu
  have h₂ := Nat.mul_le_mul_left m (Nat.succ_le_of_lt ((Nat.mul_lt_mul_left hm).mp h₁))
  rw [Nat.mul_succ] at h₂
  have := Nat.mod_add_div x m
  omega

theorem occupied (h : State n N m a w (p::l)) (hd : space n (p::l) ∣ w) :
    empty m a w = false := by
  have h₁ : a * space n (p::l) < m * value n (p::l) := by
    rw [h.fixed]
    have hb : a * shift p * shift (n.factorization p) <
        (a * shift p + p) * shift (n.factorization p) + n.factorization p := by
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
        (Nat.lt_add_of_pos_right h.head.2)
    have hh := Nat.mul_lt_mul_of_pos_right hb (space_pos n l)
    rw [mul_assoc a,mul_assoc a] at hh
    exact hh.trans_le (fill_lower n l _)
  have h₂ : m * value n (p::l) < (a+1) * space n (p::l) := by
    rw [h.fixed]
    exact blocks_lt n (p::l) a
  obtain ⟨t,ht⟩ := hd
  have ht' : 0<t := Nat.pos_of_ne_zero (by
    intro he
    have hh := (space_pos _ _).trans_le h.low
    simp [he] at ht
    omega)
  have hl := Nat.mul_lt_mul_of_pos_right h₁ ht'
  have hu := Nat.mul_lt_mul_of_pos_right h₂ ht'
  rw [mul_assoc a,←ht] at hl
  rw [mul_assoc (a+1),←ht,add_mul,one_mul] at hu
  have hg := gap h.pos (dvd_mul_of_dvd_left (dvd_mul_right _ _) t) hl hu
  exact Bool.eq_false_iff.mpr fun he => hg.not_ge (Nat.ble_eq.mp he)

end DecimalFixedPoint.Narrow
