import TailCyclic

/-! # A binary half-row needs at least half its length in corrections -/

namespace DecimalFixedPoint.Gap
noncomputable section
open Polynomial

local notation "R" => (ZMod 4)[X]

private theorem even_error (e : ℕ) :
    ∃ V : R, X^(2^e)-1 = (X-1)^(2^e) + 2*V := by
  induction e with
  | zero => exact ⟨0,by simp⟩
  | succ e ih =>
    obtain ⟨V,hv⟩ := ih
    let n := 2^e
    have he : (X : R)^n = (X-1)^n+2*V+1 := sub_eq_iff_eq_add.mp hv
    refine ⟨2*(X-1)^n*V+2*V^2+((X-1)^n+2*V),?_⟩
    rw [pow_succ,pow_mul,pow_mul,he]
    ring

private theorem twice_twice (V : R) : 2 * (2 * V) = 0 := by
  have he : (2 : R)*2 = 0 := by
    simpa only [C_ofNat,map_mul,map_zero] using
      congrArg (C : ZMod 4 →+* R) (show (2 : ZMod 4)*2 = 0 by decide)
  rw [← mul_assoc,he,zero_mul]

private theorem split_row (n : ℕ) :
    onesRow (2*n) = (X^n - 1)*onesRow n + 2*onesRow n := by
  rw [two_mul,onesRow,onesRow,Finset.sum_range_add]
  simp only [pow_add,← Finset.mul_sum]
  ring

/-- No bound on the degree of the correction polynomial U is needed. -/
theorem half_row (e : ℕ) (U : R) (hu : 2*U = 0)
    (hd : (X-1)^(2^e) ∣ onesRow (2*2^e) + U) : 2^e ≤ U.support.card := by
  let _ : Nontrivial (ZMod 4) := ⟨0,1,by decide⟩
  let n := 2^e
  have hn : 0 < n := pow_pos (by decide) _
  let A : R := (X-1)^n
  let B : R := X^n-1
  have hm : Monic B := by
    simpa using monic_X_pow_sub_C (1 : ZMod 4) hn.ne'
  obtain ⟨V,hv⟩ := even_error e
  have he : B = A + 2*V := hv
  have h2 : 2*B = 2*A := by rw [he,mul_add,twice_twice,add_zero]
  have h3 : B ∣ A*onesRow n := by
    obtain ⟨W,hw⟩ := pow_dvd_pow (X-1 : R) (show 1 ≤ n by omega)
    rw [pow_one] at hw
    change A = _ at hw
    rw [hw,mul_right_comm,onesRow,mul_geom_sum]
    exact dvd_mul_right ..
  rw [split_row] at hd
  obtain ⟨Q,hq⟩ := hd
  change B * onesRow n + 2 * onesRow n + U = A*Q at hq
  have hh : 2*(Q-onesRow n) = 0 := by
    have ht := congrArg (fun x : R => 2*x) hq
    change 2*(B*onesRow n + 2*onesRow n + U) = 2*(A*Q) at ht
    rw [mul_add,mul_add,hu,twice_twice,add_zero,add_zero,← mul_assoc,
      ← mul_assoc,← h2] at ht
    apply hm.isRegular.left
    change B*(2*(Q-onesRow n)) = B*0
    rw [mul_zero,← mul_assoc,mul_comm B,mul_sub,← ht,sub_self]
  have hz : B ∣ A*(Q-onesRow n) := by
    refine ⟨Q-onesRow n,?_⟩
    rw [he,add_mul,mul_comm 2 V,mul_assoc V,hh,mul_zero,add_zero]
  apply cyclic_cost hn
  rw [C_ofNat]
  convert dvd_sub (dvd_add hz h3) (dvd_mul_right B (onesRow n)) using 1
  rw [mul_sub,sub_add_cancel,← hq]
  ring

#print axioms half_row

end
end DecimalFixedPoint.Gap
