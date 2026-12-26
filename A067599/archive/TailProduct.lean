import TailCluster

/-! # The mod-four criterion applied to a selected set of linear factors -/

namespace DecimalFixedPoint.Gap
noncomputable section
open Polynomial

variable {D : ℕ} {ι : Type*}

private theorem twice_prod (I : Finset ι) (x y : ι → ZMod 4)
    (hx : ∀ i ∈ I, 2 * x i = 2)
    (hy : ∀ i ∈ I, 2 * y i = 0) :
    C 2 * (∏ i ∈ I, (C (x i) * X + C (y i))) =
    (C 2 : (ZMod 4)[X]) * X ^ I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hxy : C 2 * (C (x i) * X + C (y i)) = C 2 * X := by
      rw [mul_add,← mul_assoc,← map_mul,← map_mul,hx i (Finset.mem_insert_self ..),
        hy i (Finset.mem_insert_self ..),map_zero,add_zero]
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,← mul_assoc,hxy,
      mul_right_comm,ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
        (fun j hj => hy j (Finset.mem_insert_of_mem hj)),pow_succ,mul_assoc]

/-- The polynomial U accounts for factors of larger slope, as well as
a scalar unit. The remaining factors are centered at 1 before translation. -/
theorem binary_product (U Q : (ZMod 4)[X]) (b : ZMod 4) (hd : 0 < D)
    (I : Finset ι) (x y : ι → ZMod 4)
    (hu : C 2 * U = C 2)
    (hx : ∀ i ∈ I, 2 * x i = 2)
    (hy : ∀ i ∈ I, 2 * y i = 0)
    (he : binaryTail D b =
      (U * (∏ i ∈ I, (C (x i) * X + C (y i))) - C 2) * Q) : I.card ≤ 3 := by
  apply binary_cluster _ _ _ hd he
  · rw [mul_sub,← mul_assoc,hu,twice_prod I x y hx hy,← map_mul,
      show (2 : ZMod 4)*2 = 0 by decide,map_zero,sub_zero]
  · rw [sub_sub,← map_add,show (2 : ZMod 4)+2 = 0 by decide,map_zero,sub_zero]
    apply dvd_mul_of_dvd_right
    let φ : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) _
    have hv : ∀ i ∈ I, φ (x i * 0 + y i) = 0 := by
      intro i hi
      rw [mul_zero,zero_add]
      obtain ⟨j,hj⟩ : (2 : ZMod 4) ∣ y i := by
        rw [← ZMod.natCast_zmod_val (y i)]
        have hh := hy i hi
        rw [← ZMod.natCast_zmod_val (y i),twice_zero] at hh
        obtain ⟨j,hj⟩ := hh
        exact ⟨j,by rw [hj,Nat.cast_mul,Nat.cast_ofNat]⟩
      rw [hj,map_mul,map_ofNat,show (2 : ZMod 2) = 0 by decide,zero_mul]
    have hl := cluster (p := 2) (k := 2) φ x y 0 I hv
    rwa [map_zero,sub_zero,show I.card+1-2 = I.card-1 by omega] at hl

#print axioms binary_product

end
end DecimalFixedPoint.Gap
