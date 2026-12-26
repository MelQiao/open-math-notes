import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators

/-! # A determinant estimate without a factorial in the number of rows -/

namespace DecimalFixedPoint.Sparse

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ}

theorem row_bound (R : ι → ℕ) (h : ∀ i, ∑ j, (A i j).natAbs ≤ R i) :
    A.det.natAbs ≤ ∏ i, R i := by
  classical
  have h₁ := Finset.prod_le_prod (s:=Finset.univ) (fun _ _ => Nat.zero_le _)
    (fun i _ => h i)
  apply le_trans _ h₁
  rw [Fintype.prod_sum (κ:=fun _ : ι => ι) (fun i j => (A i j).natAbs)]
  let asFun : Equiv.Perm ι → (ι → ι) := fun σ => σ
  have hin : Function.Injective asFun := by
    intro σ τ he
    ext i
    exact congrFun he i
  have hn : (∑ σ : Equiv.Perm ι, ∏ i, (A i (σ i)).natAbs) ≤
      ∑ f : ι → ι, ∏ i, (A i (f i)).natAbs := by
    have hh : Finset.univ.image asFun ⊆ Finset.univ := Finset.subset_univ _
    have he := Finset.sum_le_sum_of_subset_of_nonneg
      (f:=fun f : ι → ι => ∏ i, (A i (f i)).natAbs) hh (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_image hin.injOn] at he
    exact he
  apply le_trans _ hn
  rw [← det_transpose,det_apply']
  apply (Int.natAbs_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro σ _
  rw [Int.natAbs_mul,Int.cast_id,Int.units_natAbs,one_mul]
  exact le_of_eq (Int.ofNat_injective (by simp [Finset.abs_prod]))

theorem kernel_dvd {f : ℕ} (v : ι → ZMod f) (o : ι) (ho : v o=1)
    (h : (Int.castRingHom (ZMod f)).mapMatrix A *ᵥ v = 0) : f ∣ A.det.natAbs := by
  let B := (Int.castRingHom (ZMod f)).mapMatrix A
  have hx : B *ᵥ v=0 := h
  have ht := congrArg (fun z => B.adjugate *ᵥ z) hx
  change B.adjugate *ᵥ B *ᵥ v=B.adjugate *ᵥ (0 : ι → ZMod f) at ht
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_zero] at ht
  rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Int.castRingHom (ZMod f) A.det=0
  rw [RingHom.map_det]
  change B.det=0
  simpa [ho] using congrFun ht o

theorem diagonal_ne {p : ℕ} (hp : p.Prime) (a : ι → ZMod p)
    (ha : ∀ i, a i≠0)
    (h : (Int.castRingHom (ZMod p)).mapMatrix A = diagonal a) : A.det≠0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro hz
  have he := congrArg (Int.castRingHom (ZMod p)) hz
  rw [RingHom.map_det,h,det_diagonal,map_zero] at he
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => ha i) he

end DecimalFixedPoint.Sparse
