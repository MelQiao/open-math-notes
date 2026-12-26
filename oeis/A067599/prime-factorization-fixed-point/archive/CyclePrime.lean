import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lucas certificates for the prime divisors used in the short-period check -/

namespace DecimalFixedPoint.ShortCycle

variable {p q a n : ℕ} {l : List ℕ}

theorem prime_in (hl : ∀ x ∈ l, Nat.Prime x) (hq : q.Prime) (hd : q ∣ l.prod) :
    q ∈ l := by
  induction l with
  | nil => exact False.elim (hq.not_dvd_one (by simpa only [List.prod_nil] using hd))
  | cons p l ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h|h
    · have hp := hl _ List.mem_cons_self
      exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
    exact List.mem_cons.mpr (.inr (ih (fun x h => hl _ (List.mem_cons_of_mem _ h)) h))

def mpow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%n
  | k+1, e => ((mpow n a k (e/16))^16 * a^(e%16)) % n

theorem mpow_eq (n a k e : ℕ) (he : e < 16^k) : mpow n a k e = a^e % n := by
  induction k generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    subst e
    simp [mpow]
  | succ k ih =>
    have hd : e / 16 < 16^k := by
      rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
      exact he
    rw [mpow, ih _ hd]
    have hs : a^(e/16) % n ≡ a^(e/16) [MOD n] := Nat.mod_modEq _ _
    have ht := (hs.pow 16).mul_right (a^(e%16))
    rw [← pow_mul, ← pow_add, Nat.div_add_mod'] at ht
    exact ht

def lucas (p a : ℕ) (l : List ℕ) : Bool :=
  decide (2 ≤ p ∧ p<16^40 ∧ l.prod=p-1 ∧ mpow p a 40 (p-1)=1) &&
  l.all fun q => !(mpow p a 40 ((p-1)/q) == 1)

theorem from_lucas (hl : ∀ x ∈ l, Nat.Prime x) (h : lucas p a l = true) : Nat.Prime p := by
  rw [lucas,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hp,hp',he,hw⟩,hh⟩ := h
  have modEq (d : ℕ) (hd : d≤p-1) :
      (a : ZMod p)^d=1 ↔ mpow p a 40 d = 1 := by
    rw [mpow_eq _ _ _ _ (by omega)]
    have ht := ZMod.natCast_eq_natCast_iff (a^d) 1 p
    rw [Nat.cast_pow,Nat.cast_one] at ht
    rw [ht,Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1 < p)]
  apply lucas_primality p (a : ZMod p) ((modEq _ le_rfl).mpr hw)
  intro q hq hd hv
  rw [← he] at hd
  have ht := List.all_eq_true.mp hh q (prime_in hl hq hd)
  have hb := (modEq _ (Nat.div_le_self _ _)).mp hv
  simp [hb] at ht

structure Link where
  prime : ℕ
  base : ℕ
  factors : List ℕ

def valid : List Link → List ℕ → Bool
  | [], _ => true
  | h::t, s =>
    (h.factors.all fun q => s.contains q) && lucas h.prime h.base h.factors &&
    valid t (h.prime::s)

theorem valid_primes {l : List Link} {s : List ℕ}
    (hs : ∀ q ∈ s, Nat.Prime q) (h : valid l s = true) : ∀ x ∈ l.map Link.prime, Nat.Prime x := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [valid,Bool.and_eq_true,Bool.and_eq_true] at h
    have hp : Nat.Prime a.prime := from_lucas (fun q hq =>
      hs q (by simpa using List.all_eq_true.mp h.1.1 q hq)) h.1.2
    have hu : ∀ x ∈ a.prime :: s, Nat.Prime x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hp
      exact hs _ hx
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact hp
    exact ih hu h.2 _ hq

end DecimalFixedPoint.ShortCycle
