import QuadOrders
import Mathlib.Data.Nat.Prime.Factorial

/-! # A sieve for all one- and two-digit primes -/

namespace DecimalFixedPoint.Quads
open Tiles
variable {n W b p d r : ℕ}

/-- (prime, d, r) attests divisibility at dr but not at d. -/
private def rows : List (ℕ × ℕ × ℕ) := [
  (3,1,3), (7,1,3), (11,1,11), (13,1,3), (17,2,2), (19,3,3), (23,1,11), (29,1,7),
  (31,5,3), (37,1,3), (41,1,5), (43,7,3), (47,1,23), (53,1,13), (59,1,29), (61,5,3),
  (67,11,3), (71,7,5), (73,1,2), (79,1,13), (83,1,41), (89,1,11), (97,12,2)]

private def factors := [2,3,5,7,11,13,23,29,41]

private theorem avoid {c : ℕ} (h : Pattern n W b) (hc : c ∣ b) (ho : Odd c)
    (hr : r ∈ factors) (h₁ : p ∣ series 4 (d*r)) (h₂ : ¬p ∣ series 4 d) :
    ¬p ∣ series 4 c := by
  have he : c.Coprime r := by
    simp only [factors,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|hr
    · exact Nat.coprime_two_right.mpr ho
    have ht : r.Prime := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    apply Nat.Coprime.symm
    apply ht.coprime_iff_not_dvd.mpr
    intro hd
    apply h.avoid_count _ (hd.trans hc)
    simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false]
    exact hr.imp_right Or.inr
  intro hp
  have hg := Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left c (d*r)) he
  have hd := hg.dvd_of_dvd_mul_right (Nat.gcd_dvd_right c (d*r))
  have hv := Nat.dvd_gcd hp h₁
  rw [strong_series (by decide)] at hv
  exact h₂ (hv.trans (subseries (by decide) hd))

private def check (a : ℕ × ℕ × ℕ) : Bool :=
  let (p,d,r) := a
  decide (r ∈ factors) && (10^(4*(d*r))-1)%(9999*p)==0 &&
    (10^(4*d)-1)%(9999*p)!=0

private def sieve (p : ℕ) : Bool :=
  if 1<p ∧ p≠2 ∧ p≠5 ∧
    Nat.gcd p (Nat.factorial (min 9 (p-1)))=1 then decide (p ∈ rows.map Prod.fst) else true

set_option maxRecDepth 8000 in
private theorem checked : rows.all check ∧ (List.range 100).all sieve := by decide +kernel

private theorem reduce : (10^(4*d)-1)%(9999*p)=0 ↔ p ∣ series 4 d := by
  rw [← Nat.dvd_iff_mod_eq_zero,← series_eq 4 d,Nat.add_sub_cancel,
    show 10^4-1=9999 by decide]
  exact Nat.mul_dvd_mul_iff_left (by decide)

theorem Pattern.large {c : ℕ} (h : Pattern n W b) (hc : c ∣ b) (ho : Odd c)
    (hp : p.Prime) (hd : p ∣ series 4 c) : 100≤p := by
  have hdb := hd.trans (subseries (by decide) hc : series 4 c ∣ series 4 b)
  have he : 10 ∣ 9999*series 4 b+1 := by
    rw [← show 10^4-1=9999 by decide,series_eq]
    have hh := h.hb
    simpa only [pow_one] using pow_dvd_pow 10 (show 1≤4*b by omega)
  have hu : ¬p ∣ 10 := by
    intro hc
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hdb 9999)).mpr (hc.trans he))
  have h₂ : p≠2 := by rintro rfl; exact hu (by decide)
  have h₅ : p≠5 := by rintro rfl; exact hu (by decide)
  have hg := hp.coprime_factorial_of_lt (show min 9 (p-1)<p by have := hp.pos;omega)
  by_contra! hl
  have hs := List.all_eq_true.mp checked.2 p (List.mem_range.mpr hl)
  rw [sieve,if_pos ⟨hp.one_lt,h₂,h₅,hg.gcd_eq_one⟩] at hs
  obtain ⟨⟨q,d,r⟩,hq,hp⟩ := List.mem_map.mp (of_decide_eq_true hs)
  change q=p at hp
  subst q
  have ht := List.all_eq_true.mp checked.1 _ hq
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne,ne_eq,
    reduce] at ht
  exact avoid h hc ho ht.1.1 ht.1.2 ht.2 hd

end DecimalFixedPoint.Quads
