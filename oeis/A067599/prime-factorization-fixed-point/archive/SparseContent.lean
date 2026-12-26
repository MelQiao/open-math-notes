import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The constant coefficient of a sparse multiple of the encoding -/

namespace DecimalFixedPoint.Barcode

open Polynomial

variable {B M J x q k : ℕ} {P G T : ℤ[X]}

/-- A divisor of every coefficient of a product also divides every coefficient
after one of the factors is evaluated at an arbitrary integer. -/
theorem specialize_dvd {z : ℤ} (h : C z ∣ P * G) (a : ℤ) :
    C z ∣ P * C (G.eval a) := by
  rw [← dvd_content_iff_C_dvd, content_mul] at h
  obtain ⟨H,hH⟩ := C_content_dvd G
  have hg : G.content ∣ G.eval a := by
    conv_rhs => rw [hH,eval_mul,eval_C]
    exact dvd_mul_right _ _
  exact (map_dvd C h).trans (by
    rw [map_mul]
    exact mul_dvd_mul (C_content_dvd P) (map_dvd C hg))

/-- There are k+2 long prime blocks. P includes M and the first k+1
numerators, G is the final numerator, T the encoded word times B. -/
theorem prefix_dvd (hb : 0 < B) (hc : B.Coprime q) (hx : 0 < x)
    (hp : P.eval 0 = ↑(M*J)) (hg : G.eval 0 = ↑x)
    (h1 : G.eval 1 = ↑(B*q)) (ht : T.eval 0 = ↑(10*x+B))
    (he : P * G = C (↑(B^(k+1)) : ℤ) * T) :
    ∃ δ : ℕ, δ*x = B^2 ∧ M*J = B^k*(10*B+δ) := by
  have hd := specialize_dvd (show C (↑(B^(k+1)) : ℤ) ∣ P * G from ⟨T,he⟩) 1
  have hh := map_dvd (evalRingHom (0:ℤ)) hd
  simp only [coe_evalRingHom, eval_C, eval_mul, hp, h1, ← Nat.cast_mul,
    Int.natCast_dvd_natCast] at hh
  rw [pow_succ', show M*J*(B*q)=B*(M*J*q) by ring] at hh
  obtain ⟨u,hu⟩ := (hc.pow_left k).dvd_of_dvd_mul_right
    (Nat.dvd_of_mul_dvd_mul_left hb hh)
  have he0 := congrArg (eval (0:ℤ)) he
  simp only [eval_mul, eval_C, hp, hg, ht, ← Nat.cast_mul, Nat.cast_inj] at he0
  rw [hu, pow_succ, mul_assoc, mul_assoc] at he0
  have hux : u*x = B*(10*x+B) := Nat.eq_of_mul_eq_mul_left (pow_pos hb k) he0
  have hu' : 10*B ≤ u := by
    apply Nat.le_of_mul_le_mul_right _ hx
    rw [hux, Nat.mul_add, ← mul_assoc, Nat.mul_comm B 10]
    exact Nat.le_add_right _ _
  obtain ⟨δ,hδ⟩ := Nat.exists_eq_add_of_le hu'
  refine ⟨δ, ?_, by rw [hu,hδ]⟩
  rw [hδ, add_mul, Nat.mul_add, ← mul_assoc, Nat.mul_comm B 10] at hux
  exact (Nat.add_left_cancel hux).trans (sq B).symm

end DecimalFixedPoint.Barcode
