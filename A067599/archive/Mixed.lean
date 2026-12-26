import FewCover
import Wheel

/-!
# Avoiding small factors, short periods and a further arbitrary list together

An indispensable covering period not dividing L has a prime-power divisor
p^e missing from L. Take j so that p^(j+1) already excludes all short periods.
For small p this also excludes every small prime. For large p we count the
remaining small primes in the progression 1 modulo p^e.
-/

namespace DecimalFixedPoint.Span

open Rays

variable {s : Series} {F G : Finset ℕ} {t i f p e j L : ℕ}

def Basic (s : Series) (f : ℕ) : Prop :=
  (∃ i, hits s f i) ∧ (cycle s f ≤ 1572864 ∨ (f.Prime ∧ f ≤ 10^13))

private theorem cycle_le (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d)
    (hh : hits s f i) : cycle s f ≤ f := by
  obtain ⟨k,hl,hu,hk⟩ := repeat_le hint hd hh.2 (by have := hh.1;omega)
  have he := extract (t := i) (k := k) ((Nat.dvd_div_iff_mul_dvd (hint _)).mp hh.2)
    ((Nat.dvd_div_iff_mul_dvd (hint _)).mp hk)
  exact (Nat.le_of_dvd hl (cycles.mpr he)).trans hu

private theorem long_prime (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d)
    (hb : 0 < s.b ∧ s.b ≤ 1572864) (hh : hits s f i)
    (hf : f.Prime) (ht : 1572864 < cycle s f) : cycle s f ∣ f-1 := by
  have hbig : s.b < f := hb.2.trans_lt (ht.trans_le (cycle_le hint hd hh))
  have hc := (hf.coprime_iff_not_dvd.mpr
    (fun hn => hbig.not_ge (Nat.le_of_dvd hb.1 hn))).symm
  have hu : 10^s.step ≡ 1 [MOD s.b] := by
    have h := extract (s := s) (t := 0) (k := 1) (f := 1)
      (by rw [mul_one];exact hint _) (by rw [mul_one];exact hint _)
    rwa [mul_one,mul_one] at h
  rw [cycles,Nat.modEq_and_modEq_iff_modEq_mul hc |>.symm]
  constructor
  · simpa only [pow_mul,one_pow] using hu.pow (f-1)
  have h₀ := (Nat.dvd_div_iff_mul_dvd (hint i)).mp hh.2
  have hcf : Nat.Coprime 10 f := by
    apply Nat.Coprime.coprime_dvd_right ((dvd_mul_left _ _).trans h₀)
    have hpos : 0 < s.d+s.step*i := by omega
    rw [Series.num,← Nat.sub_add_cancel hpos,pow_succ,← mul_assoc,add_comm]
    exact (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_one_right _)
  rw [← Nat.totient_prime hf,mul_comm s.step,pow_mul,← one_pow s.step]
  exact (Nat.ModEq.pow_totient hcf).pow _

private theorem small_cycle (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d)
    (hg : Basic s f) : cycle s f ≤ 10^13 := by
  obtain ⟨⟨_,hh⟩,h | h⟩ := hg
  · omega
  · exact (cycle_le hint hd hh).trans h.2

private theorem no_small (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d)
    (hG : ∀ g ∈ G, Basic s g) (hF : F.card ≤ 84864)
    (hh : ∀ j < e, (e-j)*(p-1) <
      ((G ∪ F).filter (fun g => p^(j+1) ∣ cycle s g)).card)
    (hj : j < e) (hhigh : 10^13 < p^(j+1)) : (e-j)*(p-1) < 84864 := by
  have hsub : (G ∪ F).filter (fun g => p^(j+1) ∣ cycle s g) ⊆ F := by
    intro g hg
    obtain ⟨hu,hdv⟩ := Finset.mem_filter.mp hg
    rcases Finset.mem_union.mp hu with hu | hu
    · have hb := hG g hu
      obtain ⟨_,hv⟩ := hb.1
      have hle := Nat.le_of_dvd ((divisors hint hd).positive hv) hdv
      exact False.elim (hhigh.not_ge (hle.trans (small_cycle hint hd hb)))
    · exact hu
  exact (hh j hj).trans_le ((Finset.card_le_card hsub).trans hF)


theorem enough_mixed (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d)
    (hb : 0 < s.b ∧ s.b ≤ 1572864) (hG : ∀ g ∈ G, Basic s g) (hF : F.card ≤ 84864)
    (hl : Nat.factorial 1572864 ∣ L) : Enough (cycle s) (G ∪ F) L := by
  intro p e hp hh
  by_cases he : e*p ≤ 1572864
  · exact ((powers p e hp.pos).trans (Nat.factorial_dvd_factorial he)).trans hl
  have htwo := hp.two_le
  have cheap (j : ℕ) (hj : j < e) (hs : 10^13 < p^(j+1)) :
      (e-j)*p < 169728 := by
    have h₁ := no_small hint hd hG hF hh hj hs
    have h₂ := Nat.mul_le_mul_left (e-j) (show p ≤ 2*(p-1) by omega)
    rw [mul_left_comm] at h₂
    omega
  rcases le_or_gt p 30000 with hp' | hp'
  · have hj : 43 < e := by
      by_contra! h
      have := Nat.mul_le_mul h hp'
      omega
    have hlt := cheap 43 hj ((show 10^13 < (2:ℕ)^44 by decide).trans_le
      (Nat.pow_le_pow_left htwo 44))
    rw [Nat.sub_mul] at hlt
    omega
  rcases le_or_gt p 786432 with hp'' | hp''
  · have hj : 2 < e := by
      by_contra! h
      have := Nat.mul_le_mul h hp''
      omega
    have hlt := cheap 2 hj ((show 10^13 < (30000:ℕ)^3 by decide).trans_le
      (Nat.pow_le_pow_left hp'.le 3))
    have h₂ := Nat.mul_le_mul_right p (show 1 ≤ e-2 by omega)
    rw [Nat.sub_mul] at hlt h₂
    omega
  have ep : 0 < e := Nat.pos_of_mul_pos_right (by omega : 0 < e*p)
  have hpe : 1572864 < p^e := by
    rcases (show 1 ≤ e from ep).eq_or_lt with h | h
    · rw [← h,pow_one]
      rw [← h,one_mul] at he
      exact Nat.lt_of_not_ge he
    · exact (show 1572864 < (786432:ℕ)^2 by decide).trans_le
        ((Nat.pow_le_pow_left hp''.le 2).trans (Nat.pow_le_pow_right hp.pos h))
  let V := fun g => p^e ∣ cycle s g
  have hroom : (G.filter V).card + 84864 < p := by
    apply room hp _ hp''
    intro g hg
    obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hg
    obtain ⟨⟨i,hi⟩,hu'⟩ := hG g hu
    have ht := hpe.trans_le (Nat.le_of_dvd ((divisors hint hd).positive hi) hv)
    obtain ⟨hf,hl'⟩ := hu'.resolve_left ht.not_ge
    exact ⟨hf,hl',e,hv.trans (long_prime hint hd hb hi hf ht),Nat.lt_of_not_ge he⟩
  have hcount := hh (e-1) (by omega)
  rw [Nat.sub_add_cancel ep,show e-(e-1) = 1 by omega,one_mul,Finset.filter_union] at hcount
  have hsize := (Finset.card_union_le (G.filter V) (F.filter V)).trans
    (Nat.add_le_add_left ((Finset.card_filter_le _ _).trans hF) _)
  have := hcount.trans_le hsize
  omega

theorem mixed_escape (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d)
    (hb : 0 < s.b ∧ s.b ≤ 1572864) (hG : ∀ g ∈ G, Basic s g) (hF : F.card ≤ 84864)
    (hl : Nat.factorial 1572864 ∣ L) (hl' : 0 < L) (hs : safe (s.term t) s.step L) :
    ∃ r w, r < w ∧ ∀ i, ∀ f ∈ G ∪ F, 1 < f → ¬ f ∣ s.term (r+w*i) := by
  suffices h : ∃ u, ∀ f ∈ G ∪ F, 1 < f → ¬f ∣ s.term u by
    obtain ⟨_,hu⟩ := h
    exact extend hint hd hu
  by_contra! h
  have hc : Covers (hits s) (G ∪ F) 0 := by
    intro i _
    obtain ⟨f,hf,hh⟩ := h i
    exact ⟨f,hf,hh⟩
  obtain ⟨f,_,hh,hk⟩ := (divisors hint hd).at_limit hc hl'
    (enough_mixed hint hd hb hG hF hl) t
  exact hh.1.ne' (hs f hh.2 ((cycles.mp hk).of_dvd (dvd_mul_left _ _)))

end DecimalFixedPoint.Span
