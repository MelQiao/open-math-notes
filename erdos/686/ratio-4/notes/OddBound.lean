import Erdos686.Odd

/-!
# A simple threshold for the odd-length gcd estimate

All bounds here concern integers, except the final comparison of logarithms.
Write t = k+1. The constructed threshold is at most t^(6t^9).
-/

noncomputable section
open Finset
namespace Erdos686
namespace OddLength

private lemma order_le {k t : ℕ} (ht : t = k+1) (h : 4 ≤ t) : order k + 1 ≤ t^3 := by
  subst t
  unfold order
  nlinarith

private lemma mult_le {k t N : ℕ} (ht : t = k+1) (h : 4 ≤ t) (hn : N ≤ t^3) :
    multiplier k N ≤ t^(2*t) := by
  have hp : 0 < t := by omega
  have h₁ : t ≤ t^(3+k) := Nat.le_self_pow (by omega) _
  calc
    _ = t + N * (5*t^k) := by simp only [multiplier,redBound,ht]
    _ ≤ t^(3+k) + t^3 * (5*t^k) := by gcongr
    _ = 6*t^(3+k) := by rw [pow_add]; ring
    _ ≤ t^2 * t^(3+k) := Nat.mul_le_mul_right _ (by nlinarith)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right hp (by omega)

private lemma coeff_le {k t N : ℕ} (ht : t = k+1) (h : 4 ≤ t) (hn : N ≤ t^3) :
    coeffBound k N ≤ t^(2*t^5) := by
  have hp : 0 < t := by omega
  have hi : (indices k).card ≤ t := indices_bound.trans (by omega)
  calc
    _ ≤ (t^(2*t))^((indices k).card*N) := Nat.pow_le_pow_left (mult_le ht h hn) _
    _ = t^(2*t*((indices k).card*N)) := (pow_mul _ _ _).symm
    _ ≤ t^(2*t*(t*t^3)) := Nat.pow_le_pow_right hp
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul hi hn))
    _ = _ := by ring_nf

private lemma height_le {k t N : ℕ} (ht : t = k+1) (h : 4 ≤ t) (hn : N+1 ≤ t^3) :
    height k N ≤ t^(3*t^8) := by
  have hp : 0 < t := by omega
  have hN := (Nat.le_succ N).trans hn
  have h₁ : 3 ≤ t^5 := by exact le_trans (by omega : 3 ≤ t) (Nat.le_self_pow (by decide) _)
  calc
    _ = (N*coeffBound k N)^(N+1) := by rw [pow_succ']; unfold height combined; ring
    _ ≤ (t^3 * t^(2*t^5))^(N+1) :=
      Nat.pow_le_pow_left (Nat.mul_le_mul hN (coeff_le ht h hN)) _
    _ ≤ (t^(3*t^5))^(N+1) := by
      rw [← pow_add]; exact Nat.pow_le_pow_left (Nat.pow_le_pow_right hp (by omega)) _
    _ ≤ (t^(3*t^5))^(t^3) := Nat.pow_le_pow_right (by positivity) hn
    _ = _ := by rw [← pow_mul]; ring_nf

private lemma size_le {k t N : ℕ} (ht : t = k+1) (h : 4 ≤ t) (hn : N+1 ≤ t^3) :
    size k N (height k N) ≤ t^(4*t^8) := by
  have hp : 0 < t := by omega
  have hh : 4+k ≤ t^8 := by
    have h₂ := Nat.pow_le_pow_right hp (by decide : 2 ≤ 8)
    nlinarith
  calc
    _ ≤ t^1 * t^3 * t^(3*t^8) * t^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by rw [pow_one]; omega)
        (by omega)) (height_le ht h hn)) (Nat.pow_le_pow_left (by omega) _)
    _ ≤ _ := by
      rw [← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right hp (by omega)

private lemma form_le {k t N : ℕ} (ht : t = k+1) (h : 4 ≤ t) (hn : N+1 ≤ t^3) :
    formBound k (N*height k N) ≤ t^(4*t^9) := by
  have hp : 0 < t := by omega
  have h₁ : 7 ≤ t^8 := by
    have := Nat.pow_le_pow_right hp (by decide : 2 ≤ 8)
    nlinarith
  have hk : k ≤ t^1 := by rw [pow_one]; omega
  have hb : k*(k*(4*(N*height k N)))*2 ≤ t^(4*t^8) := by
    calc
      _ ≤ t^1 * (t^1 * (t^1 * (t^3 * t^(3*t^8)))) * t^1 :=
        Nat.mul_le_mul (Nat.mul_le_mul hk (Nat.mul_le_mul hk (Nat.mul_le_mul
          (by rw [pow_one]; omega) (Nat.mul_le_mul (by omega) (height_le ht h hn)))))
          (by rw [pow_one]; omega)
      _ ≤ _ := by
        simp only [← pow_add]
        exact Nat.pow_le_pow_right hp (by omega)
  rw [formBound, ← mul_pow]
  calc
    _ ≤ t^1 * (t^(4*t^8))^k := Nat.mul_le_mul hk (Nat.pow_le_pow_left hb _)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      apply Nat.pow_le_pow_right hp
      rw [pow_succ t 8]
      nlinarith [congrArg (fun z => t^8*z) ht]

private lemma safe_le {k t N : ℕ} (ht : t = k+1) (h : 4 ≤ t) (hn : N+1 ≤ t^3) :
    safe k N (height k N) ≤ t^(6*t^9) := by
  have hp : 0 < t := by omega
  have h₁ : 2 ≤ t^8 := le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ t^(4*t^9) * (t^(4*t^8) * t^2) :=
      Nat.mul_le_mul (form_le ht h hn) (Nat.mul_le_mul (size_le ht h hn) (by nlinarith))
    _ ≤ _ := by
      simp only [← pow_add]
      apply Nat.pow_le_pow_right hp
      rw [pow_succ t 8]
      nlinarith [Nat.mul_le_mul_left (t^8) h]

lemma threshold_le {k : ℕ} (hk : 3 ≤ k) :
    threshold k ≤ (k+1)^(6*(k+1)^9) := by
  let t := k+1
  let N := order k
  have ht : t = k+1 := rfl
  have h : 4 ≤ t := by omega
  have hp : 0 < t := by omega
  have hn : N+1 ≤ t^3 := order_le ht h
  apply max_le (safe_le ht h hn)
  calc
    _ ≤ (t^(4*t^8))^t * ((t^2)^t)^N :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (size_le ht h hn) _)
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by nlinarith) _) _)
    _ ≤ (t^(4*t^8))^t * ((t^2)^t)^(t^3) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (by omega))
    _ ≤ t^(6*t^9) := by
      simp only [← pow_mul, ← pow_add]
      apply Nat.pow_le_pow_right hp
      nlinarith [Nat.pow_le_pow_right hp (by decide : 4 ≤ 9)]

/-- The integer expression used by the external abc statement, parametrized
by its innermost ceiling. -/
def tower (s : ℕ) : ℕ := 2 ^ ((2 ^ ((2 ^ s)^50))^3)

noncomputable def abcThreshold (η : ℝ) : ℕ := tower ⌈64000 / η⌉₊

private lemma specialize {k : ℕ} (hk : 3 ≤ k) :
    abcThreshold (2/(k:ℝ)^2) = tower (32000*k^2) := by
  have hp : 0 < k := by omega
  have e : (64000:ℝ) / (2/(k:ℝ)^2) = ↑(32000*k^2 : ℕ) := by
    push_cast
    field_simp
    ring
  unfold abcThreshold
  rw [e, Nat.ceil_natCast]

private lemma tower_gt (s : ℕ) : 2^s < tower s := by
  let v := 2^s
  have h : v ≤ v^50 := Nat.le_self_pow (by decide) _
  have h' : (2:ℕ)^(v^50) ≤ (2^(v^50))^3 := Nat.le_self_pow (by decide) _
  have h₁ : v < 2^(v^50) := h.trans_lt Nat.lt_two_pow_self
  exact (h₁.trans_le h').trans Nat.lt_two_pow_self

private lemma poly_lt {k : ℕ} (hk : 3 ≤ k) : 6*(k+1)^10 < tower (32000*k^2) := by
  refine lt_of_le_of_lt ?_ (tower_gt _)
  calc
    _ ≤ 2^3 * (2^(k+1))^10 := Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ ≤ (2:ℕ)^(32000*k^2) := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)

private lemma threshold_log {k x : ℕ} (hk : 3 ≤ k) (hx : 0 < x) (h : x ≤ threshold k) :
    Real.log x < tower (32000*k^2) := by
  have hr : (x:ℝ) ≤ (↑(k+1):ℝ)^(6*(k+1)^9) := by exact_mod_cast h.trans (threshold_le hk)
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hl
  calc
    _ ≤ _ := hl
    _ ≤ (↑(6*(k+1)^9 : ℕ):ℝ) * ↑(k+1) :=
      mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos (by positivity)).trans
        (sub_le_self _ zero_le_one)) (by positivity)
    _ = (↑(6*(k+1)^10 : ℕ):ℝ) := by rw [← Nat.cast_mul, mul_assoc, ← pow_succ]
    _ < _ := by exact_mod_cast poly_lt hk

end OddLength

open OddLength

/-- For odd lengths the stated external abc estimate suffices by itself.
The elementary gcd condition has been discharged above. -/
theorem four_odd_cutoff {k n m : ℕ} (hk : 3 ≤ k) (ho : Odd k) (hm : m ≥ n+k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m+i)) / (∏ i ∈ Icc 1 k, (n+i)))
    (bound : ∀ η : ℝ, 0 < η → η < 1 / 2 →
      ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → Nat.Coprime a b →
      (abcThreshold η : ℝ) ≤ Real.log c →
        (1-η) * Real.log c < Real.log ((a*b*c).primeFactors.prod id : ℕ)) :
    Real.log (↑(2*n+k+1):ℝ) < tower (32000*k^2) := by
  rcases four_odd_log hk ho hm h bound with hx | hx
  · exact threshold_log hk (Nat.succ_pos _) hx
  · rw [specialize hk] at hx
    exact hx

end Erdos686
