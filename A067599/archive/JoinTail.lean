import HitPowers
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Reading the integer quotient as an actual factorization

When the prime divisors of the quotient follow all those of the prefix,
the necessary and sufficient condition on the quotient is a(Q) = 10Q + 1.
-/

namespace DecimalFixedPoint.Progression

open OeisA67599

theorem join_digits (x y : ℕ) :
    Nat.digits 10 (concatenateNats x y) = Nat.digits 10 y ++ Nat.digits 10 x := by
  rw [Nat.digits_append_digits (by decide : 0 < 10)]
  congr 1
  change x * shift y + y = y + shift y * x
  ring

theorem join_left_cancel {x y z : ℕ} :
    concatenateNats x y = concatenateNats x z ↔ y = z := by
  rw [← Nat.digits_inj_iff (b := 10), join_digits, join_digits,
    List.append_cancel_right_eq, Nat.digits_inj_iff]

private theorem fold_join (l : List ℕ) (x y : ℕ) :
    l.foldl concatenateNats (concatenateNats x y) =
    concatenateNats x (l.foldl concatenateNats y) := by
  induction l generalizing y with
  | nil => rfl
  | cons z l ih =>
    have h : concatenateNats (concatenateNats x y) z =
        concatenateNats x (concatenateNats y z) := by
      rw [← Nat.digits_inj_iff (b := 10)]
      simp only [join_digits, List.append_assoc]
    rw [List.foldl_cons, List.foldl_cons, h, ih]

theorem append_ordered {m Q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ Q)
    (ho : ∀ p ∈ m.primeFactors, ∀ r ∈ Q.primeFactors, p < r) :
    a (m*Q) = concatenateNats (a m) (a Q) := by
  have hn : 2 ≤ m*Q := hm.trans (Nat.le_mul_of_pos_right m (by omega))
  have hl (p : ℕ) (hp : p ∈ m.primeFactorsList) (r : ℕ) (hr : r ∈ Q.primeFactorsList) :=
    ho p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)
      r (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hr)
  have hs : (m*Q).primeFactorsList = m.primeFactorsList ++ Q.primeFactorsList := by
    have h := Nat.perm_primeFactorsList_mul (by omega : m ≠ 0) (by omega : Q ≠ 0)
    apply h.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
      (Nat.primeFactorsList_sorted _).pairwise
    rw [List.pairwise_append]
    exact ⟨(Nat.primeFactorsList_sorted m).pairwise, (Nat.primeFactorsList_sorted Q).pairwise,
      fun p hp r hr => (hl p hp r hr).le⟩
  have hd : List.Disjoint m.primeFactorsList Q.primeFactorsList :=
    fun p hp hr => lt_irrefl p (hl p hp p hr)
  have h1 : m.primeFactorsList.dedup.flatMap
      (fun p => [p,(m.primeFactorsList ++ Q.primeFactorsList).count p]) =
      m.primeFactorsList.dedup.flatMap (fun p => [p,m.primeFactorsList.count p]) := by
    apply List.flatMap_congr
    intro p hp
    have he : p ∉ Q.primeFactorsList := hd (List.mem_dedup.mp hp)
    simp only [List.count_append, List.count_eq_zero_of_not_mem he, Nat.add_zero]
  have h2 : Q.primeFactorsList.dedup.flatMap
      (fun p => [p,(m.primeFactorsList ++ Q.primeFactorsList).count p]) =
      Q.primeFactorsList.dedup.flatMap (fun p => [p,Q.primeFactorsList.count p]) := by
    apply List.flatMap_congr
    intro p hp
    have he : p ∉ m.primeFactorsList := hd.symm (List.mem_dedup.mp hp)
    simp only [List.count_append, List.count_eq_zero_of_not_mem he, Nat.zero_add]
  simp only [a, if_neg (not_lt.mpr hm), if_neg (not_lt.mpr hq), if_neg (not_lt.mpr hn),
    hs, hd.dedup_append, List.flatMap_append, h1, h2, List.foldl_append]
  rw [← fold_join]
  simp [concatenateNats, Nat.digits_zero]

theorem join_shift (x y : ℕ) :
    shift (concatenateNats x y) = shift x * shift y := by
  rw [shift, join_digits, List.length_append, add_comm, pow_add]
  rfl

theorem quotient_word {m d Q : ℕ} (hd : fits m d) (he : Q = term m d)
    (hw : (Nat.digits 10 Q).length = d) :
    m*Q = concatenateNats (a m) (concatenateNats Q 1) := by
  have ht : (m-10)*Q = 10*a m*10^d+1 := by rw [he]; exact Nat.mul_div_cancel' hd
  rw [Nat.sub_mul] at ht
  change m*Q = a m*shift (concatenateNats Q 1) + (Q*10+1)
  rw [join_shift, show shift 1 = 10 by rfl, show shift Q = 10^d by rw [shift, hw],
    show a m*(10^d*10)+(Q*10+1) = 10*a m*10^d+1+10*Q by ring]
  omega

theorem quotient_fixed_iff {m d : ℕ} (hd : fits m d) (hm : 2 ≤ m)
    (hq : 2 ≤ term m d) (hw : (Nat.digits 10 (term m d)).length = d)
    (ho : ∀ p ∈ m.primeFactors, ∀ r ∈ (term m d).primeFactors, p < r) :
    a (m*term m d) = m*term m d ↔ a (term m d) = 10*term m d+1 := by
  let Q := term m d
  have he : m*Q = concatenateNats (a m) (10*Q+1) := by
    rw [quotient_word hd (rfl : Q = term m d) hw,
      show 10*Q+1 = concatenateNats Q 1 by change 10*Q+1 = Q*10+1; ring]
  rw [append_ordered hm hq ho]
  exact he.symm ▸ join_left_cancel (x := a m) (y := a Q) (z := 10*Q+1)

end DecimalFixedPoint.Progression
