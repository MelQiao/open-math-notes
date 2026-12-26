import CompositeCRT

/-! # A quadratic congruence and lifting through a known divisor of the denominator -/

namespace DecimalFixedPoint.Progression

open OeisA67599

theorem prefix_quadratic {F z l k N : ℕ} (hf : 2 ≤ F)
    (pz : z.Prime) (pl : l.Prime) (hmax : ∀ p ∈ F.primeFactors, p < z)
    (hzl : z < l) (hk : (Nat.digits 10 z).length = k)
    (hN : (Nat.digits 10 l).length = N) (hb : 10 ≤ F*z*l) :
    let G := F*z
    let m := G*l
    let C := 10*F*10^(N+1)
    let R := F*((a F*10^(k+1)+1)*10^(N+1)+1)
    G*a m = 10*(m-10) + (C*z^2+R*z+100) := by
  intro G m C R
  have hfz := hf.trans (Nat.le_mul_of_pos_right F pz.pos)
  have hmax' : ∀ p ∈ (F*z).primeFactors, p < l := by
    intro p h
    rw [Nat.primeFactors_mul (by omega) pz.ne_zero,pz.primeFactors,
      Finset.mem_union,Finset.mem_singleton] at h
    rcases h with h|rfl
    · exact lt_trans (hmax p h) hzl
    · exact hzl
  have h1 : G*a m + 100 = 10*m + (C*z^2+R*z+100) := by
    unfold m G C R
    rw [append_prime hfz pl hmax',append_prime hf pz hmax,shift,shift,hN,hk]
    ring
  have : 10 ≤ m := hb
  omega

/-- Once the smaller divisor has been selected, divisibility of the
quotient is tested by one affine form in the remaining factor v. -/
theorem small_block_test {m G H D v d r : ℕ}
    (hfit : fits m d) (he : G*a m = 10*(m-10)+H)
    (hB : m-10 = D*v) (hC : r.Coprime (G*v))
    (hD : D ∣ H*10^(d+1)+G) :
    r ∣ term m d ↔ r ∣ 10*v*10^(d+1) + (H*10^(d+1)+G)/D := by
  have hp := Nat.pos_of_dvd_of_pos (show m-10 ∣ 10*a m*10^d+1 from hfit)
    (by positivity)
  rw [hB] at hp
  have hpos := Nat.pos_of_mul_pos_right hp
  have hx : G*v*term m d = 10*v*10^(d+1)+(H*10^(d+1)+G)/D := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [show D*(G*v*term m d) = G*((D*v)*term m d) by ring,← hB,term,
      Nat.mul_div_cancel' hfit,Nat.mul_add D,Nat.mul_div_cancel' hD,
      show G*(10*a m*10^d+1) = G*a m*10^(d+1)+G by ring,he,hB]
    ring
  rw [← hx,hC.dvd_mul_left]

theorem small_block_unique {r d v w c : ℕ} (hr : r.Coprime 10)
    (hv : r ∣ 10*v*10^(d+1)+c) (hw : r ∣ 10*w*10^(d+1)+c) :
    v ≡ w [MOD r] := by
  have h := (Nat.modEq_zero_iff_dvd.mpr hv).trans (Nat.modEq_zero_iff_dvd.mpr hw).symm
  have h' := Nat.ModEq.add_right_cancel' c h
  exact Nat.ModEq.cancel_left_of_coprime hr
    (Nat.ModEq.cancel_right_of_coprime (hr.pow_right (d+1)) h')

#print axioms prefix_quadratic
#print axioms small_block_test
#print axioms small_block_unique

end DecimalFixedPoint.Progression
