import SparseContent
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-! # A three-block obstruction for denominator 2391 -/

namespace DecimalFixedPoint.Barcode

open Polynomial

private theorem rigid {F H : (ZMod 3)[X]} (h : F * H = 1) (h0 : F.eval 0 = 1) :
    F = 1 := by
  have hu : IsUnit F := ⟨⟨F,H,h,(mul_comm ..).trans h⟩,rfl⟩
  obtain ⟨c,_,hc⟩ := Polynomial.isUnit_iff.mp hu
  rw [← hc,eval_C] at h0
  rw [← hc,h0,map_one]

/-- The scaled numerators are 797 p₁, 797 p₂ and 2391 p₃ at X=1.
All three have constant coefficient one. The shifts may be arbitrary. -/
theorem no_three {F H G U V W : ℤ[X]} (hf : F.eval 0 = 1) (hh : H.eval 0 = 1)
    (hg : G.eval 0 = 1) (he : (3:ℤ) ∣ G.eval 1)
    (hid : (C (2401:ℤ)*F*H-C 10)*G =
      C 3 * (C 797 + W*(C 797 + C 10*H + V*(C 797+C 10*F+C 797*C 747972*U)))) :
    False := by
  have hd := specialize_dvd (show C (3:ℤ) ∣ (C (2401:ℤ)*F*H-C 10)*G from
    ⟨_,hid⟩) 0
  rw [hg,map_one,mul_one] at hd
  obtain ⟨D,hD⟩ := hd
  rw [hD, mul_assoc] at hid
  replace hid := mul_left_cancel₀ (show C (3:ℤ) ≠ 0 by simp) hid
  let φ : ℤ →+* ZMod 3 := Int.castRingHom (ZMod 3)
  have a : φ 2401 = 1 := by decide
  have b : φ 10 = 1 := by decide
  have c : φ 3 = 0 := by decide
  have d : φ 797 = -1 := by decide
  have e : φ 747972 = 0 := by decide
  have ht := congrArg (Polynomial.map φ) hD
  simp only [Polynomial.map_sub,Polynomial.map_mul,map_C,a,b,c,map_one,map_zero,
    one_mul,zero_mul,sub_eq_zero] at ht
  have val (p : ℤ[X]) (x : ℤ) : (p.map φ).eval (φ x) = φ (p.eval x) := by
    rw [eval_map,eval₂_at_apply]
  have f : F.map φ = 1 := rigid ht (by simp [hf])
  have h : H.map φ = 1 := rigid ((mul_comm ..).trans ht) (by simp [hh])
  have hs := congrArg (Polynomial.map φ) hid
  simp only [Polynomial.map_add,Polynomial.map_mul,map_C,b,d,e,f,h,map_one,map_zero,
    map_neg,mul_one,mul_zero,neg_add_cancel] at hs
  obtain ⟨k,hk⟩ := he
  have hg1 := val G 1
  rw [map_one,hk,map_mul,c,zero_mul] at hg1
  have hr := congrArg (eval (1:ZMod 3)) hs
  simp [hg1] at hr

end DecimalFixedPoint.Barcode
