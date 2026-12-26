import StrideDepth
import Mass37
import Mass74
import Mathlib.Data.Nat.Prime.Factorial

/-! # One dilation works for all starting positions -/

namespace DecimalFixedPoint.Span

open Rays

set_option exponentiation.threshold 3000

def stride (J : ℕ) := Nat.factorial 8192 ^ (2500*(2*J))

theorem stride_positive (J : ℕ) : 0 < stride J :=
  pow_pos (Nat.factorial_pos _) _

private theorem stride_rough {s : Series} {t : ℕ}
    (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d)
    (ht : 0 < s.term t ∧ s.term t < 2^2434)
    (ha : 1 < anchorBase s t ∧ anchorBase s t ≤ 2^2500)
    (hs : safe (s.term t) s.step (mass (2^20)))
    {k J : ℕ} (hk : 0 < k) (hj : k ≤ J)
    (hh : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ 8192) (i : ℕ) :
    (s.term (t+stride J*i)).Coprime (s.term (t+stride J*(i+k))) := by
  have hw (p : ℕ) (hp : p.Prime) (hd' : p ∣ k) : p^(2500*(2*J)) ∣ stride J :=
    pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos (hh p hp hd')) _
  have h := smooth_clean (w:=stride J) hint hd ht hs (fun p hp h =>
    hp.dvd_factorial.mp (hp.dvd_of_dvd_pow h))
  rw [Nat.coprime_iff_gcd_eq_one,stride_gcd hint hd ha.1 ha.2 hk hj hw i]
  exact (h _ (dvd_refl _)).gcd_eq_one

def start (s : Series) : ℕ := if s.c = 370 then 0 else 3

/-- J may be as large as desired. Only divisors of the positional
gap, not the magnitude of the starting index, are restricted. -/
theorem stride_family (s : Series) (hs : s = first ∨ s = second)
    {k J : ℕ} (hk : 0 < k) (hj : k ≤ J)
    (hh : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ 8192) (i : ℕ) :
    (s.term (start s+stride J*i)).Coprime (s.term (start s+stride J*(i+k))) := by
  rcases hs with rfl|rfl
  · exact stride_rough (t:=0) first_integral (by decide) (by decide +kernel)
      (by decide +kernel) mass37 hk hj hh i
  · exact stride_rough (t:=3) second_integral (by decide) (by decide +kernel)
      (by decide +kernel) mass74 hk hj hh i

/-- Every block of 8193 successive terms on this infinite progression
consists of pairwise coprime integers. -/
theorem stride_block (s : Series) (hs : s = first ∨ s = second) (i j : ℕ)
    (hij : i < j) (hji : j ≤ i+8192) :
    (s.term (start s+stride 8192*i)).Coprime (s.term (start s+stride 8192*j)) := by
  have h : j-i ≤ 8192 := by omega
  have hk := stride_family s hs (k:=j-i) (by omega) h (fun p _ hp =>
    (Nat.le_of_dvd (by omega) hp).trans h) i
  rwa [Nat.add_sub_of_le hij.le] at hk

end DecimalFixedPoint.Span
