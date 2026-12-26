import QuadSplit
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! # Quadratic characters of the three kinds of prime factors -/

namespace DecimalFixedPoint.Quads
open Tiles

variable {p c R T U : ℕ}

private theorem nz [Fact p.Prime] (hl : 100≤p) {q : ℕ} (hq : 0<q) (hr : q<100) :
    (q : ZMod p)≠0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact fun e => (not_le_of_gt (show q<p by omega)) (Nat.le_of_dvd hq e)

private theorem five [Fact p.Prime] (hl : 100≤p) :
    IsSquare (5 : ZMod p) ↔ p%5=1 ∨ p%5=4 := by
  let fact : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=5) (q:=p)
    (by decide) (by omega)
  have h₁ : IsSquare (p : ZMod 5) ↔ IsSquare (5 : ZMod p) := by simpa using h
  rw [←h₁,← ZMod.natCast_mod p 5]
  have h₅ : ¬5 ∣ p := fun d =>
    (show (5:ℕ)≠1 by decide) ((Nat.dvd_prime (Fact.out : p.Prime)).mp d |>.resolve_right (by omega))
  rcases show p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 by omega with he|he|he|he <;>
    rw [he] <;> decide +kernel

private theorem equivalence {x : ZMod p} [Fact p.Prime] (hl : 100≤p)
    (hx : x ≠ 0) (hs : IsSquare (x*5)) : IsSquare x ↔ p%5=1 ∨ p%5=4 := by
  have h₅ : (5 : ZMod p)≠0 := by exact_mod_cast nz (p:=p) hl (q:=5) (by decide) (by decide)
  rw [←five hl]
  constructor
  · intro hh
    have he : x*5/x=5 := (div_eq_iff hx).mpr (mul_comm _ _)
    exact he ▸ hs.div hh
  intro hh
  have he : x*5/5=x := (div_eq_iff h₅).mpr rfl
  exact he ▸ hs.div hh

theorem Split.first_symbol (s : Split c R T U) (hp : p.Prime)
    (hl : 100≤p) (hd : p ∣ R) : (p%8=1 ∨ p%8=7) ↔ p%5=1 ∨ p%5=4 := by
  let fact : Fact p.Prime := ⟨hp⟩
  have hx : (2 : ZMod p)≠0 := by exact_mod_cast nz (p:=p) hl (q:=2) (by decide) (by decide)
  rw [←ZMod.exists_sq_eq_two_iff (by omega)]
  apply equivalence hl hx
  have hu : 10^c ≡ 1 [MOD p] := by
    rw [←s.first]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd 9)).add_right 1
  have ht : (10 : ZMod p)^c=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu
  obtain ⟨k,hk⟩ := s.odd
  refine ⟨10^(k+1),?_⟩
  rw [← pow_add,show k+1+(k+1)=c+1 by omega,pow_succ,ht,one_mul]
  norm_num

theorem Split.second_symbol (s : Split c R T U) (hp : p.Prime)
    (hl : 100≤p) (hd : p ∣ T) : (p%8=1 ∨ p%8=3) ↔ p%5=1 ∨ p%5=4 := by
  let fact : Fact p.Prime := ⟨hp⟩
  have hx : (2 : ZMod p)≠0 := by exact_mod_cast nz (p:=p) hl (q:=2) (by decide) (by decide)
  rw [←ZMod.exists_sq_eq_neg_two_iff (by omega)]
  apply equivalence hl (neg_ne_zero.mpr hx)
  have hu : p ∣ 10^c+1 := s.second ▸ dvd_mul_of_dvd_right hd 11
  have ht : (10 : ZMod p)^c= -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ p).mpr hu
  obtain ⟨k,hk⟩ := s.odd
  refine ⟨10^(k+1),?_⟩
  rw [← pow_add,show k+1+(k+1)=c+1 by omega,pow_succ,ht]
  norm_num

theorem Split.third_symbol (s : Split c R T U) (hp : p.Prime)
    (hl : 100≤p) (hd : p ∣ U) : p%4=1 ∧ (p%5=1 ∨ p%5=4) := by
  let fact : Fact p.Prime := ⟨hp⟩
  have hu : p ∣ (10^c)^2+1 := s.third ▸ dvd_mul_of_dvd_right hd 101
  have ht : ((10 : ZMod p)^c)^2= -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ p).mpr hu
  constructor
  · have hs := ZMod.exists_sq_eq_neg_one_iff.mp
      (show IsSquare (-1 : ZMod p) from ⟨10^c,by rw [←pow_two,ht]⟩)
    have hh := hp.eq_two_or_odd
    omega
  have h₁ : (2 : ZMod p)≠0 := by exact_mod_cast nz (p:=p) hl (q:=2) (by decide) (by decide)
  have h₂ : (10 : ZMod p)≠0 := by exact_mod_cast nz (p:=p) hl (q:=10) (by decide) (by decide)
  obtain ⟨k,hk⟩ := s.odd
  rw [←five hl]
  refine ⟨(1+10^c)/(2*10^k),?_⟩
  have hne := mul_ne_zero h₁ (pow_ne_zero k h₂)
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero hne hne)]
  have h₃ : (10:ZMod p)^c=(10^k)^2*10 := by rw [hk,pow_succ,mul_comm 2,pow_mul]
  calc
    5*(2*10^k*(2*10^k)) = 2*(10:ZMod p)^c := by rw [h₃];ring
    _ = (1+10^c)*(1+10^c) := by linear_combination -ht

end DecimalFixedPoint.Quads
