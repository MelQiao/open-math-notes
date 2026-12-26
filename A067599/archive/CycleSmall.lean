import CycleOrders
import Mathlib.Data.Nat.Prime.Factorial

/-! # A sieve for all one- and two-digit primes, 113, and three-digit primes ending in 1 -/

namespace DecimalFixedPoint.Triples
open Tiles
variable {n W b p d r : ℕ}

/-- (prime, d, r) attests divisibility at dr but not at d. -/
private def rows : List (ℕ × ℕ × ℕ) := [
  (3,1,3), (7,1,2), (11,1,2), (13,1,2), (17,8,2), (19,3,2), (23,11,2),
  (29,14,2), (31,1,5), (37,1,37), (41,1,5), (43,1,7), (47,23,2), (53,1,13),
  (59,29,2), (61,10,2), (67,1,11), (71,7,5), (73,4,2), (79,1,13), (83,1,41),
  (89,22,2), (97,16,2), (113,56,2), (101,2,2), (131,65,2), (151,5,5), (181,30,2),
  (191,19,5), (211,5,2), (241,5,2), (251,25,2), (271,1,5), (281,14,2), (311,31,5),
  (331,55,2), (401,100,2), (421,70,2), (431,43,5), (461,230,2), (491,245,2), (521,26,2),
  (541,90,2), (571,95,2), (601,50,2), (631,35,3), (641,16,2), (661,110,2), (691,115,2),
  (701,350,2), (751,25,5), (761,190,2), (811,135,2), (821,410,2), (881,220,2), (911,91,5),
  (941,470,2), (971,485,2), (991,55,3)]

private def check (a : ℕ × ℕ × ℕ) : Bool :=
  let (p,d,r) := a
  decide (r ∈ forbidden) && (10^(3*(d*r))-1)%(999*p)==0 &&
    (10^(3*d)-1)%(999*p)!=0

private def sieve (p : ℕ) : Bool :=
  if (p<100 ∨ p=113 ∨ p%10=1) ∧ 1<p ∧ p≠2 ∧ p≠5 ∧
    Nat.gcd p (Nat.factorial (min 31 (p-1)))=1 then decide (p ∈ rows.map Prod.fst) else true

set_option maxRecDepth 8000 in
private theorem checked : rows.all check ∧ (List.range 1000).all sieve := by decide +kernel

private theorem reduce : (10^(3*d)-1)%(999*p)=0 ↔ p ∣ series 3 d := by
  rw [← Nat.dvd_iff_mod_eq_zero,← series_eq 3 d,Nat.add_sub_cancel,
    show 10^3-1=999 by decide]
  exact Nat.mul_dvd_mul_iff_left (by decide)

theorem Pattern.exclude (h : Pattern n W b) (hp : p.Prime) (hd : p ∣ series 3 b)
    (hl : p<1000) : 100≤p ∧ p≠113 ∧ p%10≠1 := by
  have he : 10 ∣ 999*series 3 b+1 := by
    rw [← show 10^3-1=999 by decide,series_eq]
    have hh := h.hb
    simpa only [pow_one] using pow_dvd_pow 10 (show 1≤3*b by omega)
  have hu : ¬p ∣ 10 := by
    intro hc
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hd 999)).mpr (hc.trans he))
  have h₂ : p≠2 := by rintro rfl; exact hu (by decide)
  have h₅ : p≠5 := by rintro rfl; exact hu (by decide)
  have hg := hp.coprime_factorial_of_lt (show min 31 (p-1)<p by have := hp.pos;omega)
  by_contra hh
  have hs := List.all_eq_true.mp checked.2 p (List.mem_range.mpr hl)
  rw [sieve,if_pos ⟨by omega,hp.one_lt,h₂,h₅,hg.gcd_eq_one⟩] at hs
  obtain ⟨⟨q,d,r⟩,hq,hp⟩ := List.mem_map.mp (of_decide_eq_true hs)
  change q=p at hp
  subst q
  have ht := List.all_eq_true.mp checked.1 _ hq
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne,ne_eq,
    reduce] at ht
  exact h.avoid ht.1.1 ht.1.2 ht.2 hd

end DecimalFixedPoint.Triples
