import Numerous

/-!
# A gain of 10^H below 10^(2D) when D ≥ 132 (H+2)^2

The bound applies when the final prime is repeated, and also when
there are at least 8H+10 distinct primes, regardless of the final exponent.
-/

namespace DecimalFixedPoint

variable {X D H : ℕ}

private theorem digits_polynomial (g : ℕ) : (g+1)^2 ≤ 10^g := by
  induction g with
  | zero => decide
  | succ g ih =>
    rw [pow_succ 10]
    exact (show (g+1+1)^2 ≤ (g+1)^2*10 by nlinarith [Nat.zero_le g,Nat.zero_le (g^2)]).trans (Nat.mul_le_mul_right _ ih)

/-- The short-prefix option fits into the smaller power of ten. -/
private theorem enumeration_cost (h : 132*(H+2)^2 ≤ D) :
    (10^23*(8*D+1))^(2*H) ≤ 10^(D-H) := by
  let a := 4*(H+1)
  let g := D/a
  have ha : 0 < a := by unfold a; omega
  have hg : 33*(H+1) ≤ g := (Nat.le_div_iff_mul_le ha).mpr
    (by unfold a; nlinarith)
  have lo : g*a ≤ D := Nat.div_mul_le_self _ _
  have hi : D < (g+1)*a := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self g)
  have hb : 8*D+1 ≤ 10^g := by
    apply le_trans _ (digits_polynomial g)
    unfold a at hi
    nlinarith [Nat.mul_le_mul_right (g+1) hg]
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul_left (10^23) hb) (2*H)).trans
  rw [← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold a at lo
  exact Nat.le_sub_of_add_le (by nlinarith [Nat.mul_le_mul_right H hg])

private theorem few_cost (h : 132*(H+2)^2 ≤ D) :
    10^(120+20*(8*H+10)+2*(8*H+10)^2) ≤ (10:ℕ)^(D-H) := by
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.le_sub_of_add_le (by nlinarith)

private theorem budget (h : 132*(H+2)^2 ≤ D) :
    600*10^(D-H)*(D-H+1)^2*2*(2*D+1)*(16*D+1) +
        (10^23*(8*D+1))^(2*H)*(2*D+1) + 10^(120+20*(8*H+10)+2*(8*H+10)^2) ≤
      250000*10^(D-H)*D^4 := by
  have hD : 1 ≤ D := by nlinarith [Nat.zero_le H,Nat.zero_le (H^2)]
  have h₁ : 600*10^(D-H)*(D-H+1)^2*2*(2*D+1)*(16*D+1) ≤ 244800*10^(D-H)*D^4 := by
    calc
      _ ≤ 600*10^(D-H)*(2*D)^2*2*(3*D)*(17*D) := by
        apply Nat.mul_le_mul _ (by omega)
        apply Nat.mul_le_mul _ (by omega)
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  have h₂ : (10^23*(8*D+1))^(2*H)*(2*D+1) + 10^(120+20*(8*H+10)+2*(8*H+10)^2) ≤
      5200*10^(D-H)*D^4 := by
    apply (Nat.add_le_add (Nat.mul_le_mul_right _ (enumeration_cost h)) (few_cost h)).trans
    rw [← Nat.mul_succ, mul_comm 5200,mul_assoc]
    exact Nat.mul_le_mul_left _ (by have := Nat.le_self_pow (by decide : 4 ≠ 0) D; omega)
  rw [add_assoc]
  exact (Nat.add_le_add h₁ h₂).trans_eq (by ring)

/-- Many prime factors alone give the same gain, with no upper bound on them. -/
theorem many_saving (hX : X ≤ 10^(2*D)) (h : 132*(H+2)^2 ≤ D) :
    manyCount X (8*H+10) ≤ 250000*10^(D-H)*D^4 :=
  (manyCount_le hX (show H ≤ D by nlinarith)).trans
    ((Nat.le_add_right _ _).trans (budget h))

/-- An unconditional bound with a stretched exponential saving for a repeated last prime. -/
theorem repeated_last_saving (hX : X ≤ 10^(2*D)) (h : 132*(H+2)^2 ≤ D) :
    repeatedLastCount X ≤ 250000*10^(D-H)*D^4 :=
  (repeatedLastCount_le X (8*H+10)).trans
    ((Nat.add_le_add_right (manyCount_le hX (show H ≤ D by nlinarith)) _).trans (budget h))

end DecimalFixedPoint
