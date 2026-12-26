import HitIndex

/-! # The appearance period of a prime external to the denominator -/

namespace DecimalFixedPoint.Progression

theorem hit_stride {m r H t p : ℕ} (hp : p.Prime) (hP : ¬p ∣ m-10)
    (hH : 0 < H) (hd : ∀ i, fits m (r+H*i)) (ht : p ∣ term m (r+H*t)) :
    let o := orderOf (10 : ZMod p)
    let g := Nat.gcd o H
    let k := o / g
    let I := (p-1)/o
    p-1 = I*g*k ∧
    (∀ D d : ℕ, D ∣ I → d ∣ k → d*g*D ∣ p-1) ∧
    ∀ s, p ∣ term m (r+H*s) ↔ s ≡ t [MOD k] := by
  have : Fact p.Prime := ⟨hp⟩
  have h10 : ¬p ∣ 10 := by
    intro h
    have he := ((coprime_word (hd t)).of_dvd_left (dvd_mul_of_dvd_left h _)).of_dvd_right ht
    exact (Nat.coprime_primes hp hp).mp he rfl
  have hn : (10 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 10 p).mp h10
  have hpos : 0 < p-1 := by have := hp.one_lt; omega
  have hfin : IsOfFinOrder (10 : ZMod p) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p-1, hpos, ZMod.pow_card_sub_one_eq_one hn⟩
  have hh : IsOfFinOrder ((10 : ZMod p)^H) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p-1, hpos, ZMod.pow_card_sub_one_eq_one (pow_ne_zero H hn)⟩
  have ho := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hn)
  intro o g k I
  have he : p-1 = I*g*k := by
    rw [mul_assoc, show g*k = o from Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    exact (Nat.div_mul_cancel ho).symm
  refine ⟨he, fun D d hD hd' => ?_, fun s => ?_⟩
  · rw [he, mul_comm _ D, mul_comm d g, ← mul_assoc]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_right hD g) hd'
  have hs : p ∣ term m (r+H*s) ↔ p ∣ OeisA67599.a m*10^(r+H*s+1)+1 := by
    refine ⟨term_hit (hd s), fun h => ?_⟩
    apply (hp.dvd_mul.mp _).resolve_left hP
    rw [term, Nat.mul_div_cancel' (hd s)]
    rwa [show 10*OeisA67599.a m*10^(r+H*s) = OeisA67599.a m*10^(r+H*s+1) by ring]
  rw [hs, hit_orbit hp h10 (term_hit (hd t) ht)]
  change _ ↔ s ≡ t [MOD orderOf (10 : ZMod p) / Nat.gcd (orderOf (10 : ZMod p)) H]
  rw [← orderOf_pow' _ hH.ne', ← hh.pow_eq_pow_iff_modEq, ← pow_mul, ← pow_mul,
    hfin.pow_eq_pow_iff_modEq]
  exact ⟨fun h => Nat.ModEq.add_left_cancel' _ (Nat.ModEq.add_right_cancel' _ h),
    fun h => (h.add_left r).add_right 1⟩

end DecimalFixedPoint.Progression
