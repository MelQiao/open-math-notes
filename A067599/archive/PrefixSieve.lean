import PrefixClass

/-! # Short local periods and a single forbidden lift even at a divisor of the denominator -/

namespace DecimalFixedPoint.Period

theorem lift_period {x D q : ℕ} (hx : 1 ≤ x) (hh : x ≡ 1 [MOD D]) (hd : q ∣ D) :
    x^q ≡ 1 [MOD D*q] := by
  have he : (x:ZMod q) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hh.of_dvd hd)
    rwa [Nat.cast_one] at this
  have hg : q ∣ ∑ i ∈ Finset.range q, x^i := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [repeat_class he]
    exact (ZMod.natCast_eq_zero_iff q q).mpr (dvd_refl _)
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' (Nat.one_le_pow q x hx),← geom_sum_mul_of_one_le hx, mul_comm D]
  exact mul_dvd_mul hg ((Nat.modEq_iff_dvd' hx).mp hh.symm)

theorem joint_period {x D q : ℕ} (hx : 1 ≤ x) (hh : x ≡ 1 [MOD D])
    (hq : q.Prime) (hco : x.Coprime q) :
    ∃ k : ℕ, 0 < k ∧ k ≤ q ∧ x^k ≡ 1 [MOD D*q] := by
  by_cases hd : q ∣ D
  · exact ⟨q,hq.pos,le_rfl,lift_period hx hh hd⟩
  have hc := (hq.coprime_iff_not_dvd.mpr hd).symm
  refine ⟨q-1,Nat.sub_pos_of_lt hq.one_lt,Nat.sub_le _ _,
    (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨?_,Nat.ModEq.pow_card_sub_one_eq_one hq hco⟩⟩
  simpa only [one_pow] using hh.pow (q-1)

theorem quotient_step {D A V b : ℕ} (hD : 0 < D) (i : ℕ) :
    ((A+10*D*b*i)*V+1)/D = (A*V+1)/D+10*b*V*i := by
  have h : (A+10*D*b*i)*V+1 = A*V+1+D*(10*b*V*i) := by ring
  rw [h,Nat.add_mul_div_left _ _ hD]

theorem forbidden_lift {D A V b q : ℕ} (hD : 0 < D) (hA : D ∣ A*V+1)
    (hq : (10*b*V).Coprime q) (hq0 : 0 < q) :
    ∃ y : ℕ, ∀ i : ℕ, D*q ∣ (A+10*D*b*i)*V+1 ↔ i ≡ y [MOD q] := by
  let c := (A*V+1)/D
  obtain ⟨y,hy⟩ := linear (b:=c) (c:=0) hq0 hq
  refine ⟨y,fun i => ?_⟩
  have hv : (A+10*D*b*i)*V+1 = D*(10*b*V*i+c) := by
    unfold c
    rw [mul_add,Nat.mul_div_cancel' hA]
    ring
  rw [hv,mul_dvd_mul_iff_left hD.ne',← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime hq.symm (Nat.ModEq.add_right_cancel' c (h.trans hy.symm))
  · intro h
    exact ((h.mul_left _).add_right _).trans hy

#print axioms joint_period
#print axioms forbidden_lift

end DecimalFixedPoint.Period
