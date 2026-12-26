import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # A determinant test with a common reference point -/

namespace DecimalFixedPoint.Progression

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : Matrix ι ι ℤ} {o i : ι} {p : ℕ}

theorem reference_dvd (hne : i ≠ o) (c : ZMod p)
    (he : ∀ j, (A i j : ZMod p) = c * A o j) : (p:ℤ) ∣ A.det := by
  let B := (Int.castRingHom (ZMod p)).mapMatrix A
  have hx : B i=c • B o := by
    funext j
    simpa [B] using he j
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Int.castRingHom (ZMod p) (A.det)=0
  rw [RingHom.map_det]
  change B.det=0
  calc
    _ = (B.updateRow i (B i)).det := by rw [updateRow_eq_self]
    _ = c*(B.updateRow i (B o)).det := by rw [hx,det_updateRow_smul]
    _ = 0 := by
      rw [det_zero_of_row_eq hne (by simp [hne.symm]),mul_zero]

omit [DecidableEq ι] in
private theorem size_prod (f : ι → ℤ) : (∏ i, f i).natAbs=∏ i,(f i).natAbs := by
  apply Int.ofNat_injective
  simp [Finset.abs_prod]

theorem determinant_bound (R : ι → ℕ) (h : ∀ i j, (A i j).natAbs ≤ R i) :
    A.det.natAbs ≤ (Fintype.card ι).factorial * ∏ i,R i := by
  rw [det_apply']
  apply (Int.natAbs_sum_le _ _).trans
  have term (σ : Equiv.Perm ι) :
      ((Equiv.Perm.sign σ:ℤ) * ∏ j, A (σ j) j).natAbs ≤ ∏ i,R i := by
    rw [Int.natAbs_mul, Int.units_natAbs,one_mul,size_prod,← Equiv.prod_comp σ R]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun j _ => h (σ j) j)
  simpa [Fintype.card_perm] using (Finset.sum_le_sum
    (s:=Finset.univ) (fun σ _ => term σ))

/-- Each ordinary row agrees up to scale with the special row modulo its
own modulus. Pairwise coprimality lets us multiply all these moduli. -/
theorem reference_vanish (o : ι) (P R : ι → ℕ)
    (hc : ∀ i, i≠o → ∀ j, j≠o → i≠j → IsCoprime (P i:ℤ) (P j:ℤ))
    (he : ∀ i, i≠o → ∃ c : ZMod (P i), ∀ j, (A i j : ZMod (P i)) = c * A o j)
    (h : ∀ i j, (A i j).natAbs ≤ R i)
    (hlt : (Fintype.card ι).factorial * (∏ i,R i) < ∏ i ∈ Finset.univ.erase o,P i) :
    A.det=0 := by
  let l := Finset.univ.erase o
  have hd : (∏ i ∈ l,(P i:ℤ)) ∣ A.det := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj
      exact hc i (Finset.mem_erase.mp hi).1 j (Finset.mem_erase.mp hj).1
    intro i hi
    have hh := (Finset.mem_erase.mp hi).1
    obtain ⟨c,hc'⟩ := he i hh
    exact reference_dvd hh c hc'
  rw [← Nat.cast_prod,Int.natCast_dvd] at hd
  by_contra hn
  exact (lt_of_le_of_lt (determinant_bound R h) hlt).not_ge
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd)

end DecimalFixedPoint.Progression
