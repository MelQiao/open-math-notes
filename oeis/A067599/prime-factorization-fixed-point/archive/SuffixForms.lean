import PeriodCost
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Congruences on the affine chart and on the line at infinity -/

namespace DecimalFixedPoint.Fiber

open Finset

variable {ι : Type*} (I : Finset ι) (w : ι → ℤ) (i j k : ι → ℕ) {D : ℕ}

def form (x y z : ℤ) := ∑ l ∈ I, w l * x^(i l) * y^(j l) * z^(k l)

private theorem scale (hd : ∀ l ∈ I, i l + j l + k l = D) (x y z r : ℤ) :
    form I w i j k (r*x) (r*y) (r*z) = r^D * form I w i j k x y z := by
  unfold form
  rw [mul_sum]
  apply sum_congr rfl
  intro l hl
  rw [← hd l hl,pow_add,pow_add,mul_pow,mul_pow,mul_pow]
  ring

private theorem congr_form {x y z a b c q : ℤ} (hx : x ≡ a [ZMOD q])
    (hy : y ≡ b [ZMOD q]) (hz : z ≡ c [ZMOD q]) :
    form I w i j k x y z ≡ form I w i j k a b c [ZMOD q] := by
  classical
  unfold form
  induction I using Finset.induction_on with
  | empty => simp
  | @insert l I hl ih =>
    rw [sum_insert hl,sum_insert hl]
    exact ((((Int.ModEq.refl (w l)).mul (hx.pow _)).mul (hy.pow _)).mul (hz.pow _)).add ih

theorem from_center (hd : ∀ l ∈ I, i l + j l + k l = D)
    {A B Q p r s : ℤ} (hp : IsCoprime p Q)
    (hx : A ≡ Q*r [ZMOD p]) (hy : B ≡ Q*s [ZMOD p])
    (h : form I w i j k A B Q = 0) :
    p ∣ form I w i j k r s 1 := by
  have hc : form I w i j k A B Q ≡ form I w i j k (Q*r) (Q*s) (Q*1) [ZMOD p] :=
    congr_form I w i j k hx hy (by rw [mul_one])
  rw [h,scale I w i j k hd] at hc
  exact hp.pow_right.dvd_of_dvd_mul_left (Int.modEq_zero_iff_dvd.mp hc.symm)

theorem to_direction (hd : ∀ l ∈ I, i l + j l + k l = D)
    {A B Q c d U C : ℤ} (hc : IsCoprime Q C)
    (hx : U*A ≡ C*(-d) [ZMOD Q]) (hy : U*B ≡ C*c [ZMOD Q])
    (h : form I w i j k A B Q = 0) :
    Q ∣ form I w i j k (-d) c 0 := by
  have hz : U*Q ≡ C*0 [ZMOD Q] := by
    rw [mul_zero]
    exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have he := congr_form I w i j k hx hy hz
  rw [scale I w i j k hd,scale I w i j k hd,h,mul_zero] at he
  exact hc.pow_right.dvd_of_dvd_mul_left (Int.modEq_zero_iff_dvd.mp he.symm)

#print axioms from_center
#print axioms to_direction

end DecimalFixedPoint.Fiber
