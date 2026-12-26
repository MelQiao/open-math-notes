import DecimalOrder

/-! # The two extension-degree identities for the original integer quotients -/

namespace DecimalFixedPoint.DecimalLift

variable {q : ℤ} {f : ℕ}

private theorem recover {B c : ℤ} (hb : B*q ≡ 1 [ZMOD 25600])
    (hi : c*B ≡ 1 [ZMOD 25600]) : q^4-1 ≡ c^4-1 [ZMOD 25600] := by
  have h : 1*q ≡ c*1 [ZMOD 25600] := (hi.symm.mul_right q).trans (by
    rw [mul_assoc]
    exact hb.mul_left c)
  rw [one_mul,mul_one] at h
  exact (h.pow 4).sub (Int.ModEq.refl _)

private theorem reduce_dvd {a c M : ℤ} (h : a ≡ c [ZMOD 25600]) (hm : M ∣ 25600) :
    M ∣ a ↔ M ∣ c := (h.of_dvd hm).dvd_iff

theorem family37 (hf : f ≠ 0) (h : 2177*q ≡ 1 [ZMOD 25600]) :
    part (q^(4*f)-1) = 2560*part f := by
  have hc := recover (c := 10113) h (by decide)
  apply fourth_part (e := 9) hf
  all_goals rw [reduce_dvd hc (by decide)];decide

theorem family74 (hf : f ≠ 0) (h : 2391*q ≡ 1 [ZMOD 25600]) :
    part (q^(4*f)-1) = 160*part f := by
  have hc := recover (c := 4711) h (by decide)
  apply fourth_part (e := 5) hf
  all_goals rw [reduce_dvd hc (by decide)];decide

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem part_mono {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : part x ∣ part y := by
  have nd := Int.natAbs_ne_zero.mpr hy
  have le (p : ℕ) [Fact p.Prime] : padicValInt p x ≤ padicValInt p y :=
    (padicValNat_dvd_iff_le nd).mp
      (pow_padicValNat_dvd.trans (Int.natAbs_dvd_natAbs.mpr h))
  exact mul_dvd_mul (pow_dvd_pow _ (le 2)) (pow_dvd_pow _ (le 5))

theorem neighbors {c : ℕ} (h : 2 ∣ q-1) (hf : q^(4*f)-1 ≠ 0)
    (hc : part (q^(4*f)-1) = (4*c)*part f) :
    part (q^f-1) ∣ c*f ∧ part (q^f+1) ∣ c*f := by
  have hu : 2 ∣ q^f-1 := by
    rw [← geom_sum_mul]
    exact dvd_mul_of_dvd_right h _
  have hv : 2 ∣ q^f+1 := by
    rw [show q^f+1=q^f-1+2 by ring]
    exact dvd_add hu (dvd_refl _)
  have hw : 2 ∣ (q^f)^2+1 := by
    rw [show (q^f)^2+1=(q^f-1)*(q^f+1)+2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left hu _) (dvd_refl _)
  have he : q^(4*f)-1=(q^f-1)*(q^f+1)*((q^f)^2+1) := by
    rw [mul_comm 4,pow_mul];ring
  have factor (x : ℤ) (hd : 4*x ∣ q^(4*f)-1) : part x ∣ c*f := by
    have hx : x ≠ 0 := by
      rintro rfl
      rw [mul_zero,zero_dvd_iff] at hd
      contradiction
    have ha : part (4*x)=4*part x := by
      have h₂ := val_eq (a := 4) (e := 2) (by decide : Nat.Prime 2)
        (by decide) (by decide)
      have h₅ := padicValInt.eq_zero_of_not_dvd (p := 5) (z := 4) (by decide)
      unfold part
      rw [padicValInt.mul (by decide : (4:ℤ) ≠ 0) hx,
        padicValInt.mul (by decide : (4:ℤ) ≠ 0) hx,h₂,h₅,zero_add,pow_add]
      ring
    have h₁ := part_mono hd hf
    rw [ha,hc,mul_assoc 4,mul_dvd_mul_iff_left (by decide : (4:ℕ) ≠ 0)] at h₁
    exact h₁.trans (mul_dvd_mul_left c (part_dvd f))
  rw [he] at factor
  constructor
  · apply factor
    rw [mul_assoc,mul_comm 4]
    apply mul_dvd_mul_left
    rw [show (4:ℤ) = 2*2 by decide]
    exact mul_dvd_mul hv hw
  · apply factor
    rw [mul_comm (q^f-1),mul_assoc,mul_comm 4]
    apply mul_dvd_mul_left
    rw [show (4:ℤ) = 2*2 by decide]
    exact mul_dvd_mul hu hw

#print axioms family37
#print axioms family74
#print axioms neighbors

end DecimalFixedPoint.DecimalLift
