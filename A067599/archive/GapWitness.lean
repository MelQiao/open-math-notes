import GapChoose
import GapPower
import Mathlib.Algebra.Field.ZMod

/-! # A low Hasse derivative distinguishes polynomials of different reduced degrees -/

namespace DecimalFixedPoint.Gap

noncomputable section
open Polynomial

variable {p k N u : ℕ} [hp : Fact p.Prime]

theorem of_reduced (hk : 0 < k) (φ : ZMod (p^k) →+* ZMod p)
    (x : ZMod (p^k)) (h : φ x ≠ 0) : IsUnit x := by
  have : NeZero (p^k) := ⟨(pow_pos hp.out.pos _).ne'⟩
  have he := ZMod.natCast_zmod_val x
  rw [← he,map_natCast,Ne,ZMod.natCast_eq_zero_iff] at h
  rw [← he,ZMod.isUnit_natCast_iff_not_dvd_pow hp.out hk]
  exact h

theorem different (hk : 0 < k) (U f : (ZMod (p^k))[X]) (hu : U.natDegree ≤ u)
    (hf : f.natDegree ≤ N) (hu0 : ∃ i, IsUnit (U.coeff i))
    (hf0 : ∃ i, u < i ∧ IsUnit (f.coeff i)) :
    ∃ j, 0 < j ∧ j ≤ depth p k N ∧ U * hasseDeriv j f ≠ f * hasseDeriv j U := by
  let φ : ZMod (p^k) →+* ZMod p := ZMod.castHom (dvd_pow_self _ hk.ne') _
  obtain ⟨h,hh,hh'⟩ := hf0
  have hf' : (f.map φ).coeff h ≠ 0 := by rw [coeff_map]; exact (hh'.map φ).ne_zero
  have hU : U.map φ ≠ 0 := by
    obtain ⟨i,hi⟩ := hu0
    intro he
    exact (hi.map φ).ne_zero (by rw [← coeff_map,he,coeff_zero])
  have hF : f.map φ ≠ 0 := by intro he; rw [he,coeff_zero] at hf'; contradiction
  let s := (f.map φ).natDegree
  let r := (U.map φ).natDegree
  let b := p^k * N.factorial - 1
  have hrs : r < s :=
    lt_of_le_of_lt (natDegree_map_le.trans hu) (hh.trans_le (le_natDegree_of_ne_zero hf'))
  have hs : s ≤ N := natDegree_map_le.trans hf
  have hn : 0 < N := by omega
  obtain ⟨j,hj,hjN,hd⟩ := detect (p := p) hk hrs hs
  by_contra! hc
  have eqn (i : ℕ) (hi : i ≤ j) : U * hasseDeriv i f = f * hasseDeriv i U := by
    by_cases he : i = 0
    · simp [he,mul_comm]
    exact hc i (Nat.pos_of_ne_zero he) (hi.trans hjN)
  let W := f * U ^ b
  have hW : hasseDeriv j W = 0 :=
    clear U f (pow_pos hp.out.pos _) hu0 hj (hjN.trans (depth_le _ _ hn)) eqn
  have he : W.map φ = f.map φ * (U.map φ)^b := by unfold W; rw [Polynomial.map_mul,Polynomial.map_pow]
  have hdg : (W.map φ).natDegree = s + r*b := by
    rw [he, natDegree_mul hF (pow_ne_zero _ hU), natDegree_pow]
    simp only [r,s,mul_comm]
  have hw : IsUnit (W.coeff (s+r*b)) := by
    apply of_reduced hk φ
    rw [← coeff_map, ← hdg,coeff_natDegree,leadingCoeff_ne_zero]
    rw [he]
    exact mul_ne_zero hF (pow_ne_zero _ hU)
  have hjl : j ≤ s+r*b := by
    by_contra! hl
    exact hd (by rw [Nat.choose_eq_zero_of_lt hl]; exact dvd_zero _)
  have hz := congrArg (fun q : (ZMod (p^k))[X] => q.coeff (s+r*b-j)) hW
  simp only [hasseDeriv_coeff,Nat.sub_add_cancel hjl,coeff_zero] at hz
  apply hd
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  exact hw.mul_right_cancel (hz.trans (zero_mul _).symm)

end
end DecimalFixedPoint.Gap

