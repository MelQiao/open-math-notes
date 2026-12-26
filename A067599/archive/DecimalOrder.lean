import QuadraticLift
import Mathlib.Data.Int.ModEq

/-! # What remains of the decimal part after removing the denominator -/

namespace DecimalFixedPoint.DecimalLift

variable {p f : ℕ}

theorem scalar_lift {z : ℤ} (hp : p=2 ∨ p=5) (hf : f ≠ 0)
    (hz : 20 ∣ z-1) (hc : z-1 ≠ 0) :
    padicValInt p (z^f-1) = padicValInt p (z-1) + padicValNat p f := by
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨m,hm,he⟩ := lift_core pp hf
  obtain ⟨w,hw⟩ := decimal_lift hz hp (padicValNat p f) m
  rw [he] at hw
  have hu : ¬(p:ℤ) ∣ m+p*w := by
    intro hu
    have h := dvd_sub hu (dvd_mul_right (p:ℤ) w)
    rw [add_sub_cancel_right,Int.natCast_dvd_natCast] at h
    exact hm h
  have hv : (m:ℤ)+p*w ≠ 0 := fun h => hu (by rw [h];exact dvd_zero _)
  have hn : ((p:ℤ) ^ padicValNat p f) ≠ 0 :=
    pow_ne_zero _ (Int.natCast_ne_zero.mpr pp.ne_zero)
  rw [hw,padicValInt.mul (mul_ne_zero hc hn) hv,padicValInt.mul hc hn,
    int_power pp,padicValInt.eq_zero_of_not_dvd hu,add_zero]

theorem val_eq {a : ℤ} {e : ℕ} (hp : p.Prime) (h₁ : (p:ℤ)^e ∣ a)
    (h₂ : ¬(p:ℤ)^(e+1) ∣ a) : padicValInt p a = e := by
  let : Fact p.Prime := ⟨hp⟩
  have ha : a ≠ 0 := fun h => h₂ (by rw [h];exact dvd_zero _)
  unfold padicValInt
  rw [← Int.natCast_pow,Int.natCast_dvd,padicValNat_dvd_iff_le
    (Int.natAbs_ne_zero.mpr ha)] at h₁ h₂
  omega

def part (a : ℤ) := 2^padicValInt 2 a * 5^padicValInt 5 a

theorem part_dvd (n : ℕ) : part n ∣ n := by
  unfold part
  rw [padicValInt.of_nat,padicValInt.of_nat]
  exact (((show Nat.Coprime 2 5 by decide).pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd
    pow_padicValNat_dvd pow_padicValNat_dvd

/-- No bound on the extension degree f is needed. -/
theorem fourth_part {q : ℤ} {e : ℕ} (hf : f ≠ 0)
    (h₂ : (2:ℤ)^e ∣ q^4-1) (h₂' : ¬(2:ℤ)^(e+1) ∣ q^4-1)
    (h₅ : (5:ℤ) ∣ q^4-1) (h₅' : ¬(5:ℤ)^2 ∣ q^4-1)
    (hz : 20 ∣ q^4-1) :
    part (q^(4*f)-1) = (2^e*5)*part f := by
  have hc : q^4-1 ≠ 0 := fun h => h₅' (by rw [h];exact dvd_zero _)
  unfold part
  rw [pow_mul,scalar_lift (Or.inl rfl) hf hz hc,scalar_lift (Or.inr rfl) hf hz hc,
    val_eq (by decide : Nat.Prime 2) h₂ h₂',
    val_eq (e := 1) (by decide : Nat.Prime 5) (by rwa [pow_one]) h₅',
    padicValInt.of_nat,padicValInt.of_nat,pow_add,pow_add,pow_one]
  ring

#print axioms scalar_lift
#print axioms part_dvd
#print axioms fourth_part

end DecimalFixedPoint.DecimalLift
