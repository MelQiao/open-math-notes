import CycleSmall
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! # A prime of odd order for 10 cannot be 11 or 73 modulo 80 -/

namespace DecimalFixedPoint.Triples
open Tiles

variable {n W b p : ℕ}

theorem Pattern.square (h : Pattern n W b) (hd : p ∣ series 3 b) :
    IsSquare (10 : ZMod p) := by
  have hb := Nat.coprime_two_right.mp (h.coprime (by decide : 2 ∈ forbidden))
  obtain ⟨k,hk⟩ := (show Odd (3*b) from (by decide : Odd 3).mul hb)
  have hu : 10^(3*b) ≡ 1 [MOD p] := by
    rw [← series_eq 3 b]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd (10^3-1))).add_right 1
  have ht : (10 : ZMod p)^(3*b)=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu
  refine ⟨10^(k+1),?_⟩
  rw [← pow_add,show k+1+(k+1)=3*b+1 by omega,pow_succ,ht,one_mul]

theorem Pattern.mod80 (h : Pattern n W b) (hp : p.Prime) (hd : p ∣ series 3 b)
    (hl : 1000≤p) : p%80≠11 ∧ p%80≠73 := by
  let fact : Fact p.Prime := ⟨hp⟩
  let five : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ht (q : ℕ) (hq : 0<q) (hr : q<p) : (q : ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun e => (not_le_of_gt hr) (Nat.le_of_dvd hq e)
  have h₂ : (2 : ZMod p)≠0 := by exact_mod_cast ht 2 (by decide) (by omega)
  have h₅ : (5 : ZMod p)≠0 := by exact_mod_cast ht 5 (by decide) (by omega)
  have he : IsSquare (2 : ZMod p) ↔ IsSquare (5 : ZMod p) := by
    constructor
    · intro ha
      have he : (10 : ZMod p)/2=5 := (div_eq_iff h₂).mpr (by norm_num)
      exact he ▸ (h.square hd).div ha
    intro ha
    have he : (10 : ZMod p)/5=2 := (div_eq_iff h₅).mpr (by norm_num)
    exact he ▸ (h.square hd).div ha
  have h₀ := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=5) (q:=p)
    (by decide) (by omega)
  have h₁ : IsSquare (p : ZMod 5) ↔ IsSquare (5 : ZMod p) := by simpa using h₀
  rw [ZMod.exists_sq_eq_two_iff (by omega),← h₁,← ZMod.natCast_mod p 5] at he
  constructor
  · intro hh
    rw [show p%5=1 by omega] at he
    have := he.mpr (by decide +kernel)
    omega
  intro hh
  rw [show p%5=3 by omega] at he
  have ht := he.mp (by omega)
  exact (by decide +kernel : ¬IsSquare ((3:ℕ) : ZMod 5)) ht

end DecimalFixedPoint.Triples
