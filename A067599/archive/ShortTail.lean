import ShortFront
import ShortCheck
import Tail

/-! # Reading the last block of a short-period prefix -/

namespace DecimalFixedPoint.ShortPeriod

open OeisA67599 Progression

variable {m h V w k t p y z : ℕ}

theorem Data.divides (H : Data m h V w k t) (hz : 10^z ≤ 10*a m) :
    10^z ∣ V*a m+k := by
  obtain ⟨hw,_,_,_,_,_⟩ := entry H.row
  have he := H.ha
  have h₁ : 10*a m<10^t := by
    apply Nat.lt_of_mul_lt_mul_left (a:=V)
    have := Nat.mul_lt_mul_of_pos_right hw (by positivity : 0<10^t)
    rw [mul_assoc 10 w] at this
    rw [mul_left_comm V]
    omega
  have ht := (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp (hz.trans_lt h₁)
  rw [he]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ ht.le) _

theorem Data.last (H : Data m h V w k t) :
    ∃ q ∈ m.primeFactors, (∀ p ∈ m.primeFactors, p≤q) ∧
      3 ≤ m.factorization q ∧ ((ends V k).card=0 ∨
        (5 ≤ m.factorization q ∧ 2*(ends V k).card < m.factorization q)) := by
  obtain ⟨l,q,he⟩ := Tail.split_factors H.hm
  have hq : q ∈ m.primeFactors := by
    rw [Nat.primeFactors,List.mem_toFinset,← List.mem_dedup,he]
    simp
  have ht := (Nat.primeFactorsList_sorted m).pairwise.sublist
    (List.dedup_sublist m.primeFactorsList)
  rw [he,List.pairwise_append] at ht
  have hmax (p : ℕ) (hp : p ∈ m.primeFactors) : p≤q := by
    rw [Nat.primeFactors,List.mem_toFinset,← List.mem_dedup,he,List.mem_append,
      List.mem_singleton] at hp
    rcases hp with hp|rfl
    · exact ht.2.2 _ hp _ List.mem_cons_self
    exact le_rfl
  have hp := Nat.prime_of_mem_primeFactors hq
  refine ⟨q,hq,hmax,last_cost H hp (H.all_large q hq) (exponent_pos H.hm hq) ?_⟩
  let C := Tail.code m l
  let e := m.factorization q
  have ha : a m=(C*shift q+q)*shift e+e := by
    simp only [a, if_neg (not_lt.mpr H.hm), he, Nat.primeFactorsList_count_eq,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  have h₀ : q*shift e≤a m :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ (C*shift q))).trans (by omega)
  have hz : shift q*shift e ∣ V*a m+k := by
    have h₁ := Nat.mul_le_mul_right (shift e) (shift_le hp.pos)
    rw [mul_assoc] at h₁
    have hx := h₁.trans (Nat.mul_le_mul_left 10 h₀)
    rw [shift,shift,← pow_add] at hx ⊢
    exact H.divides hx
  apply (Nat.dvd_add_iff_right (dvd_mul_left (shift q*shift e) (V*C))).mpr
  convert hz using 1
  rw [ha]
  unfold e
  ring

end DecimalFixedPoint.ShortPeriod
