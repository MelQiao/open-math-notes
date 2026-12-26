import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! # Rotating decimal powers and summing the rounding errors -/

namespace DecimalFixedPoint.Sparse

variable {D h f x t y u w z : ℕ} [NeZero D]

def level (h t : ℕ) (j : Fin D) := (j.val+t)*h/D

def turn (t : ℕ) (j : Fin D) : Fin D :=
  ⟨(j.val+t)%D, Nat.mod_lt _ (NeZero.pos _)⟩

@[simp] theorem turn_zero (j : Fin D) : turn 0 j=j := by
  ext
  simp [turn,Nat.mod_eq_of_lt j.isLt]

theorem level_wrap (h t : ℕ) (j : Fin D) :
    level h t j=level h 0 (turn t j)+h*((j.val+t)/D) := by
  let q := (j.val+t)/D
  let r := (j.val+t)%D
  have he : (j.val+t)*h=r*h+D*(h*q) := by
    rw [show D*(h*q)=D*q*h by ring,← add_mul]
    exact congrArg (·*h) (Nat.mod_add_div (j.val+t) D).symm
  unfold level turn
  simp only [add_zero]
  rw [he,Nat.add_mul_div_left _ _ (NeZero.pos D)]

theorem periodic_level (hf : f ∣ 10^h-1) (t : ℕ) (j : Fin D) :
    (10:ZMod f)^(level h 0 (turn t j))=10^(level h t j) := by
  have hp := (Nat.modEq_iff_dvd' (Nat.one_le_pow h 10 (by decide))).mpr hf
  have hp' : (10:ZMod f)^h=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hp.symm
  rw [level_wrap h t j,pow_add,pow_mul,hp',one_pow,mul_one]

theorem sum_level (h t : ℕ) :
    (∑ j : Fin D, level h t j)=(∑ j : Fin D, level h 0 j)+t*h := by
  induction t with
  | zero => simp
  | succ t ih =>
    let F := fun i : ℕ => (i+t)*h/D
    have ht : F D=F 0+h := by
      unfold F
      rw [add_comm D,add_mul,zero_add,Nat.add_mul_div_left _ _ (NeZero.pos D)]
    have hu : (∑ j : Fin D, level h (t+1) j)=∑ k ∈ Finset.range D, F (k+1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => F (k+1)) D]
      apply Finset.sum_congr rfl
      intro j _
      unfold F level
      rw [show (j.val+1+t)=j.val+(t+1) by omega]
    have hw : (∑ j : Fin D, level h t j)=∑ k ∈ Finset.range D, F k :=
      Fin.sum_univ_eq_sum_range F D
    have hy := (Finset.sum_range_succ F D).symm.trans (Finset.sum_range_succ' F D)
    rw [ht,← hw,← hu,ih] at hy
    rw [add_mul,one_mul]
    omega

/-- Exponents x and y are compared after removing t and u periods. -/
theorem align (he : D*y+t*h ≤ D*x+u*h) (j : Fin D) :
    y+level h t j ≤ x+level h u j := by
  unfold level
  rw [← Nat.mul_add_div (NeZero.pos D) y,← Nat.mul_add_div (NeZero.pos D) x]
  apply Nat.div_le_div_right
  rw [add_mul,add_mul]
  omega

def cost (h x t y u : ℕ) (j : Fin D) :=
  x+level h u j-(y+level h t j)

theorem cost_eq (he : D*y+t*h ≤ D*x+u*h) (j : Fin D) :
    cost h x t y u j+(y+level h t j)=x+level h u j :=
  Nat.sub_add_cancel (align he j)

theorem cost_le (ha : D*y+t*h ≤ D*x+u*h) (hb : D*x+z*h ≤ D*w+t*h)
    (j : Fin D) : cost h x t y u j ≤ cost h w z y u j := by
  have hx := cost_eq ha j
  have hy := align hb j
  unfold cost at *
  omega

theorem sum_cost (he : D*y+t*h ≤ D*x+u*h) :
    (∑ j : Fin D, cost h x t y u j)+D*y+t*h=D*x+u*h := by
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => cost_eq he j)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at hs
  rw [sum_level h t,sum_level h u] at hs
  omega

end DecimalFixedPoint.Sparse
