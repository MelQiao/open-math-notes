import RayLift

/-! # Permutations of the residues at the denominator primes -/

namespace DecimalFixedPoint.Rays

set_option exponentiation.threshold 85000
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private theorem exact_val {p n j : ℕ} (hp : p.Prime)
    (ha : p^j ∣ n) (hb : ¬p^(j+1) ∣ n) : padicValNat p n = j := by
  let : Fact p.Prime := ⟨hp⟩
  have h : n ≠ 0 := by rintro rfl; exact hb (dvd_zero _)
  rw [padicValNat_dvd_iff_le h] at ha hb
  omega

theorem first_data : IntegralRay first := by
  constructor <;> decide +kernel

theorem first_mod_7 (k i j : ℕ) :
    first.term i ≡ first.term j [MOD 7^k] ↔ i ≡ j [MOD 7^k] := by
  have hp : Nat.Prime 7 := by decide +kernel
  have hv : padicValNat 7 (10^first.step-1) = padicValNat 7 first.b + 0 := by
    rw [exact_val (n := 10^first.step-1) (j := 1) hp (by decide +kernel) (by decide +kernel),
      exact_val (n := first.b) (j := 1) hp (by decide +kernel) (by decide +kernel)]
  exact first_data.congruence hp (by decide +kernel) (by decide +kernel) hv k i j

theorem first_mod_311 (k i j : ℕ) :
    first.term i ≡ first.term j [MOD 311^k] ↔ i ≡ j [MOD 311^k] := by
  have hp : Nat.Prime 311 := by decide +kernel
  have hv : padicValNat 311 (10^first.step-1) = padicValNat 311 first.b + 0 := by
    rw [exact_val (n := 10^first.step-1) (j := 1) hp (by decide +kernel) (by decide +kernel),
      exact_val (n := first.b) (j := 1) hp (by decide +kernel) (by decide +kernel)]
  exact first_data.congruence hp (by decide +kernel) (by decide +kernel) hv k i j

theorem second_data : IntegralRay second := by
  constructor <;> decide +kernel

theorem second_mod_3 (k i j : ℕ) :
    second.term i ≡ second.term j [MOD 3^(k+1)] ↔ i ≡ j [MOD 3^k] := by
  have hp : Nat.Prime 3 := by decide +kernel
  have hv : padicValNat 3 (10^second.step-1) = padicValNat 3 second.b + 1 := by
    rw [exact_val (n := 10^second.step-1) (j := 2) hp (by decide +kernel) (by decide +kernel),
      exact_val (n := second.b) (j := 1) hp (by decide +kernel) (by decide +kernel)]
  exact second_data.congruence hp (by decide +kernel) (by decide +kernel) hv k i j

theorem second_mod_797 (k i j : ℕ) :
    second.term i ≡ second.term j [MOD 797^k] ↔ i ≡ j [MOD 797^k] := by
  have hp : Nat.Prime 797 := by decide +kernel
  have hv : padicValNat 797 (10^second.step-1) = padicValNat 797 second.b + 0 := by
    rw [exact_val (n := 10^second.step-1) (j := 1) hp (by decide +kernel) (by decide +kernel),
      exact_val (n := second.b) (j := 1) hp (by decide +kernel) (by decide +kernel)]
  exact second_data.congruence hp (by decide +kernel) (by decide +kernel) hv k i j

theorem third_data : IntegralRay third := by
  constructor <;> decide +kernel

theorem third_mod_83339 (k i j : ℕ) :
    third.term i ≡ third.term j [MOD 83339^k] ↔ i ≡ j [MOD 83339^k] := by
  have hp : Nat.Prime 83339 := by
    refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
    have h : ∀ m : Fin 289, 2 ≤ m.val → ¬m.val ∣ 83339 := by decide +kernel
    intro m hl hu
    have hb : Nat.sqrt 83339 < 289 := by decide +kernel
    exact h ⟨m,hu.trans_lt hb⟩ hl
  have hv : padicValNat 83339 (10^third.step-1) = padicValNat 83339 third.b + 0 := by
    rw [exact_val (n := 10^third.step-1) (j := 1) hp (by decide +kernel) (by decide +kernel),
      exact_val (n := third.b) (j := 1) hp (by decide +kernel) (by decide +kernel)]
  exact third_data.congruence hp (by decide +kernel) (by decide +kernel) hv k i j

theorem first_mod (k i j : ℕ) :
    first.term i ≡ first.term j [MOD 2177^k] ↔ i ≡ j [MOD 2177^k] := by
  have h : Nat.Coprime (7^k) (311^k) :=
    (((by decide +kernel : Nat.Coprime 7 311).pow_left k).pow_right k)
  rw [show 2177=7*311 by rfl,mul_pow,← Nat.modEq_and_modEq_iff_modEq_mul h,
    ← Nat.modEq_and_modEq_iff_modEq_mul h,first_mod_7,first_mod_311]

theorem first_full (k : ℕ) : Full first (2177^k) :=
  full_of_congruence (by positivity) (first_mod k)

theorem second_full (k : ℕ) : Full second (797^k) :=
  full_of_congruence (by positivity) (second_mod_797 k)

theorem third_full (k : ℕ) : Full third (83339^k) :=
  full_of_congruence (by positivity) (third_mod_83339 k)

theorem second_two (i : ℕ) : second.term i ≡ 2 [MOD 3] := by
  have h : second.term i ≡ second.term 0 [MOD 3] :=
    (second_mod_3 0 i 0).mpr (by simp [Nat.ModEq,Nat.mod_one])
  exact h.trans (by decide +kernel : second.term 0 ≡ 2 [MOD 3])

#print axioms first_full
#print axioms second_full
#print axioms third_full
#print axioms second_two

end DecimalFixedPoint.Rays
