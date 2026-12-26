import EvenData
import Tail

/-!
# Exact interval tests for the suffix

Suppose a suffix of length l has odd product y and numerical prefix a,
with my ending in 2. For any t ≥ l, the open interval
(a 10^t, (a+1) 10^t) contains m times the padded product y 10^(t-l).
If y is a square, padding by an even number of digits preserves squareness.
-/

namespace DecimalFixedPoint.Even

variable {a m y l t : ℕ}

theorem lift_mono {b : Bool} {u v : ℕ} (h : u ≤ v) : lift b u ≤ lift b v := by
  cases b
  · exact h
  · exact Nat.mul_le_mul h h

theorem unpad_le (hm : m*y%10 = 2) (ho : y%2 = 1) (f : ℕ) (hl : l ≤ t) :
    unpad m f t (y*10^(t-l)) ≤ l := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    change (bif Nat.beq ((y*10^(t+1-l))%10) 0 then
      unpad m f t (y*10^(t+1-l)/10)
      else bif Nat.beq ((y*10^(t+1-l))%2) 1 && Nat.beq (m*(y*10^(t+1-l))%10) 2
        then t+1 else f) ≤ l
    by_cases he : l = t+1
    · subst l
      have h : y%10 ≠ 0 := by omega
      simp only [Nat.sub_self, pow_zero, mul_one, Bool.cond_eq_ite, Bool.and_eq_true,
        Nat.beq_eq, if_neg h, if_pos (And.intro ho hm), le_refl]
    · rw [show t+1-l = t-l+1 by omega, pow_succ, ← mul_assoc,
        Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide)]
      exact ih (by omega)

structure Interval (a m y l : ℕ) : Prop where
  lower : a*10^l < m*y
  upper : m*y < (a+1)*10^l
  odd : y%2 = 1
  last : m*y%10 = 2

theorem Interval.pad (h : Interval a m y l) (ht : l ≤ t) :
    a*10^t < m*(y*10^(t-l)) ∧ m*(y*10^(t-l)) < a*10^t + 10^t := by
  have hl := Nat.mul_lt_mul_of_pos_right h.lower (by positivity : 0 < (10:ℕ)^(t-l))
  have hu := Nat.mul_lt_mul_of_pos_right h.upper (by positivity : 0 < (10:ℕ)^(t-l))
  rw [mul_assoc a, ← pow_add, Nat.add_sub_of_le ht, mul_assoc m] at hl
  rw [mul_assoc (a+1), ← pow_add, Nat.add_sub_of_le ht, mul_assoc m, add_mul, one_mul] at hu
  exact ⟨hl,hu⟩

/-- Only the inequalities checked on both sides of z+1 are needed.
There is no analytic or computational hypothesis about the estimate. -/
theorem limit_le {b : Bool} (h : Interval a m y l) (ht : l ≤ t)
    (hz : ∃ i, lift b i = y*10^(t-l)) : limit b a m t ≤ l := by
  let z := bif b then guess (a*10^t/m) else a*10^t/m
  change (bif Nat.ble (a*10^t+1) (m*lift b z) then 0
          else bif Nat.ble (m*lift b (z+2)+1) (a*10^t+10^t) then 0
          else bif Nat.ble (m*lift b (z+1)+1) (a*10^t+10^t)
            then unpad m (t+1) t (lift b (z+1)) else t+1) ≤ l
  simp only [Bool.cond_eq_ite, Nat.ble_eq]
  split
  · exact Nat.zero_le _
  rename_i hlo
  split
  · exact Nat.zero_le _
  rename_i hhi
  obtain ⟨i,hi⟩ := hz
  obtain ⟨h₁,h₂⟩ := h.pad ht
  rw [← hi] at h₁ h₂
  have h₃ : z < i := by
    by_contra! hw
    have := Nat.mul_le_mul_left m (lift_mono (b := b) hw)
    omega
  have h₄ : i < z+2 := by
    by_contra! hw
    have := Nat.mul_le_mul_left m (lift_mono (b := b) hw)
    omega
  rw [← show i = z+1 by omega, if_pos (by omega), hi]
  exact unpad_le h.last h.odd _ ht

theorem limit_upper (b : Bool) (a m t : ℕ) : limit b a m t ≤ t+1 := by
  have hu (i n r : ℕ) : unpad m (i+1) n r ≤ max n (i+1) := by
    induction n generalizing r with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      change (bif Nat.beq (r%10) 0 then unpad m (i+1) n (r/10)
        else bif Nat.beq (r%2) 1 && Nat.beq (m*r%10) 2 then n+1 else i+1) ≤ _
      have := ih (r/10)
      simp only [Bool.cond_eq_ite]
      split_ifs <;> omega
  have hh (r : ℕ) := hu t t r
  simp only [limit, Bool.cond_eq_ite]
  split_ifs <;> first | exact Nat.zero_le _ | exact le_rfl | simpa using hh _

theorem integer_le (h : Interval a m y l) : limit false a m (order m) ≤ l := by
  by_cases ht : l ≤ order m
  · exact limit_le h ht ⟨_,rfl⟩
  exact (limit_upper ..).trans (by omega)

theorem sq_le (h : Interval a m y l) (hs : ∃ x, y = x*x) (ht : l ≤ t)
    (he : (t-l)%2 = 0) : limit true a m t ≤ l := by
  obtain ⟨x,rfl⟩ := hs
  apply limit_le h ht
  refine ⟨x*10^((t-l)/2), ?_⟩
  change (x*10^((t-l)/2))*(x*10^((t-l)/2)) = x*x*10^(t-l)
  rw [mul_mul_mul_comm, ← pow_add, show (t-l)/2+(t-l)/2=t-l by omega]

theorem square_le (h : Interval a m y l) (hs : ∃ x, y = x*x) :
    squareLimit a m ≤ l := by
  let t := order (a*m)
  let r := limit true a m (t-1)
  change lo (limit true a m t) (bif Nat.ble (r+1) t then r else t+1) ≤ l
  have hlo (u v : ℕ) : lo u v = min u v := by
    change (bif Nat.ble u v then u else v) = min u v
    simp only [Bool.cond_eq_ite, Nat.ble_eq]
    split <;> omega
  simp only [hlo, Bool.cond_eq_ite, Nat.ble_eq]
  by_cases ht : l ≤ t
  · by_cases he : (t-l)%2 = 0
    · exact (min_le_left ..).trans (sq_le h hs ht he)
    · have hr : r ≤ l := sq_le h hs (by omega) (by omega)
      rw [if_pos (by omega)]
      exact (min_le_right ..).trans hr
  · exact (min_le_left ..).trans ((limit_upper ..).trans (by omega))

theorem possible_square (h : Interval a m y l) (hs : ∃ x, y = x*x) :
    noSquare m = false := by
  obtain ⟨x,rfl⟩ := hs
  have hv := h.last
  have hz : m*(x*x)%5 = 2 := by omega
  rw [Nat.mul_mod m, Nat.mul_mod x] at hz
  have hh : m%5 = 2 ∨ m%5 = 3 := by
    have chk : ∀ u v : Fin 5, u.val * (v.val*v.val%5)%5 = 2 →
        u.val = 2 ∨ u.val = 3 := by decide +kernel
    exact chk ⟨m%5,by omega⟩ ⟨x%5,by omega⟩ hz
  simp only [noSquare, Bool.not_eq_false', Bool.or_eq_true, Nat.beq_eq]
  exact hh

end DecimalFixedPoint.Even
