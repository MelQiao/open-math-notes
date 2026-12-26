import HitPowers
import Mathlib.FieldTheory.Finite.Basic

/-! # Two simultaneous power residues forced by a prime factor -/

namespace DecimalFixedPoint.Progression

open OeisA67599

theorem power_of_order_index {p : ℕ} (hp : p.Prime) {o D : ℕ}
    (ho : o ∣ p-1) (hd : D ∣ (p-1)/o) (x : ZMod p) (hx : x^o = 1) :
    ∃ y : ZMod p, y^D = x := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 0 < p-1 := by have := hp.one_lt; omega
  have : NeZero o := ⟨(Nat.pos_of_dvd_of_pos ho hp1).ne'⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hu
  have hr : IsPrimitiveRoot (u : ZMod p) (p-1) := by
    rw [← hu, ← orderOf_units]
    exact IsPrimitiveRoot.orderOf _
  have hi := hr.pow hp1 (Nat.div_mul_cancel ho).symm
  obtain ⟨i, _, hi⟩ := hi.eq_pow_of_pow_eq_one hx
  obtain ⟨k, hk⟩ := hd
  rw [hk, ← pow_mul, show D*k*i = k*i*D by ring, pow_mul] at hi
  exact ⟨(u : ZMod p)^(k*i), hi⟩

theorem hit_index {m d p D : ℕ} (hd : fits m d) (hp : p.Prime) (hf : p ∣ term m d)
    (hi : D ∣ (p-1) / orderOf (10 : ZMod p)) :
    ∃ u v : ZMod p, u^D = 10 ∧ v^D = -(a m : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have he := term_hit hd hf
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat] at he
  have hx : -(a m : ZMod p) * 10^(d+1) = 1 := by
    rw [neg_mul, eq_neg_of_add_eq_zero_left he, neg_neg]
  have h10 : (10 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.succ_ne_zero d), mul_zero] at hx
    exact zero_ne_one hx
  have ho := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one h10)
  have ha : (-(a m : ZMod p))^orderOf (10 : ZMod p) = 1 := by
    have h := congrArg (fun z : ZMod p => z^orderOf (10 : ZMod p)) hx
    rwa [mul_pow, ← pow_mul, mul_comm (d+1), pow_mul, pow_orderOf_eq_one, one_pow,
      mul_one, one_pow] at h
  obtain ⟨u,hu⟩ := power_of_order_index hp ho hi _ (pow_orderOf_eq_one (10 : ZMod p))
  obtain ⟨v,hv⟩ := power_of_order_index hp ho hi _ ha
  exact ⟨u,v,hu,hv⟩

end DecimalFixedPoint.Progression
