import PhaseCRT

/-! # Modular certificates for the rational index -7/10 in the second series -/

namespace DecimalFixedPoint.Span.Tenth

open Rays

def C : ℕ := 32992927863697691568871960070380017970439413174966320214621965168594476037802040574626380067777082086589238703389532625056195295690462042424197827657867934086205604762694617076871484957585630225289

def M : ℕ := 76498352753470858388685874585236005114966051778141719205882480698323365813890937049330486493775239507748548698215555816735355740529467805403701000536682489776825266061

def U : ℕ := 38449579111443696802063777678268945320082702454914057464744890683847080628368118612453374322355362748812723222132493199940779481698198949511666575779447192006880982180000001

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

theorem cert : 10^230 = 74^100 + 2391*(2^100*C) ∧
    0 < M ∧ M.Coprime 10 ∧ U ≡ 1 [MOD 10^7] ∧ M ∣ 10*U+7 := by decide +kernel

private theorem reduce (n j e : ℕ) : calcPow n j 1 e = 10^e%n := by
  rw [calcPow_eq,one_pow,one_mul]

theorem far_period : 10^(199*(10^7*M)) ≡ 1 [MOD C] := by
  have he : calcPow C 8 1 (199*(10^7*M)) = 1%C := by decide +kernel
  rw [reduce] at he
  exact he

theorem far_clear : Nat.Coprime C (74*10^(137+199*U)+1) := by
  have he : Nat.gcd C (74*calcPow C 8 1 (137+199*U)+1) = 1 := by decide +kernel
  rw [reduce] at he
  have h := ((Nat.mod_modEq (10^(137+199*U)) C).mul_left 74).add_right 1
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,← h.gcd_eq,Nat.gcd_comm]
  exact he

theorem early : 0 < second.term 1 ∧ second.term 1 < 2^1112 := by decide +kernel

theorem near_clear : safe (second.term 1) 199 (10^1112) :=
  proveSafe _ _ _ 10 _ _ rfl rfl (by decide +kernel)

end DecimalFixedPoint.Span.Tenth
