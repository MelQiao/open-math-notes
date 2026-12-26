import Moduli
import Cover

/-!
# Avoiding a bounded number of factors, without a bound on their sizes or periods

The period of a divisor f is computed modulo b*f. This is important even if
the denominator b divides every numerator, because f need not be coprime to b.
-/

namespace DecimalFixedPoint.Span

open Rays

variable {s : Series} {t f k x y K : ℕ}

def hits (s : Series) (f i : ℕ) : Prop := 1 < f ∧ f ∣ s.term i

noncomputable def cycle (s : Series) (f : ℕ) :=
  orderOf ((10 : ZMod (s.b * f))^s.step)

theorem cycles : cycle s f ∣ k ↔ 10^(s.step*k) ≡ 1 [MOD s.b*f] := by
  rw [cycle, orderOf_dvd_iff_pow_eq_one, ← pow_mul, ← ZMod.natCast_eq_natCast_iff]
  simp

private theorem same_le (hint : ∀ i, s.b ∣ s.num i) (h : x ≤ y)
    (hx : hits s f (t+x)) (hy : hits s f (t+y)) : x ≡ y [MOD cycle s f] := by
  rw [Nat.modEq_iff_dvd' h,cycles]
  apply extract ((Nat.dvd_div_iff_mul_dvd (hint _)).mp hx.2)
  rw [Nat.add_assoc,Nat.add_sub_of_le h]
  exact (Nat.dvd_div_iff_mul_dvd (hint _)).mp hy.2

theorem divisors (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d) :
    Classes (hits s) (cycle s) where
  positive := by
    intro f t hh
    have h₀ := (Nat.dvd_div_iff_mul_dvd (hint t)).mp hh.2
    have hc : Nat.Coprime 10 (s.b*f) := by
      apply Nat.Coprime.coprime_dvd_right h₀
      have hpos : 0 < s.d+s.step*t := by omega
      rw [Series.num,← Nat.sub_add_cancel hpos,pow_succ,← mul_assoc,add_comm]
      exact (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_one_right _)
    have hm : 0 < s.b*f := Nat.pos_of_dvd_of_pos h₀ (Nat.succ_pos _)
    apply Nat.pos_of_dvd_of_pos _ (Nat.totient_pos.mpr hm)
    rw [cycles,mul_comm s.step,pow_mul,← one_pow s.step]
    exact (Nat.ModEq.pow_totient hc).pow _
  same := by
    intro f t x y hx hy
    rcases le_total x y with h | h
    · exact same_le hint h hx hy
    · exact (same_le hint h hy hx).symm
  back := by
    intro f t d hk hh
    have h := (((cycles.mp hk).mul_left (10^(s.d+s.step*t))).mul_left s.c).add_right 1
    rw [mul_one,← pow_add,add_assoc s.d,← mul_add] at h
    exact ⟨hh.1,(Nat.dvd_div_iff_mul_dvd (hint _)).mpr
      ((h.dvd_iff (dvd_refl _)).mp ((Nat.dvd_div_iff_mul_dvd (hint _)).mp hh.2))⟩

theorem escape_finite (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d)
    (hs : safe (s.term t) s.step (mass K)) (F : Finset ℕ) (hf : F.card ≤ K) (N : ℕ) :
    ∃ i, N ≤ i ∧ ∀ f ∈ F, 1 < f → ¬ f ∣ s.term i := by
  by_contra! h
  have hc : Covers (hits s) F N := by
    intro i hi
    obtain ⟨f,hf,hu⟩ := h i hi
    exact ⟨f,hf,hu⟩
  obtain ⟨f,_,hh,hk⟩ := (divisors hint hd).at_point hc hf t
  exact hh.1.ne' (hs f hh.2 ((cycles.mp hk).of_dvd (dvd_mul_left _ _)))

/-- A single escaping index produces a full progression. -/
theorem extend (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d)
    {F : Finset ℕ} {u : ℕ} (hu : ∀ f ∈ F, 1 < f → ¬ f ∣ s.term u) :
    ∃ r w, r < w ∧ ∀ i, ∀ f ∈ F, 1 < f → ¬ f ∣ s.term (r+w*i) := by
  let w := ∏ f ∈ F, max 1 (cycle s f)
  have hw : 0 < w := Finset.prod_pos fun _ _ => lt_of_lt_of_le (by decide) (le_max_left _ _)
  refine ⟨u%w,w,Nat.mod_lt _ hw,?_⟩
  intro i f hF h1 hfu
  have hh : hits s f (u%w+w*i) := ⟨h1,hfu⟩
  have h := divisors hint hd
  have hcw : cycle s f ∣ w := by
    have ht := Finset.dvd_prod_of_mem (fun g => max 1 (cycle s g)) hF
    rwa [max_eq_right (show 1 ≤ cycle s f from h.positive hh)] at ht
  have hr := h.back (dvd_mul_of_dvd_left hcw i) hh
  have hk := cycles.mp (dvd_mul_of_dvd_left hcw (u/w))
  have hx := (((hk.mul_left (10^(s.d+s.step*(u%w)))).mul_left s.c).add_right 1)
  rw [mul_one,← pow_add,add_assoc s.d,← mul_add,Nat.mod_add_div] at hx
  exact hu _ hF h1 ((Nat.dvd_div_iff_mul_dvd (hint _)).mpr
    ((hx.dvd_iff (dvd_refl _)).mpr ((Nat.dvd_div_iff_mul_dvd (hint _)).mp hr.2)))

/-- The escaping indices contain a complete arithmetic progression. -/
theorem escape_progression (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d)
    (hs : safe (s.term t) s.step (mass K)) (F : Finset ℕ) (hf : F.card ≤ K) :
    ∃ r w, r < w ∧ ∀ i, ∀ f ∈ F, 1 < f → ¬ f ∣ s.term (r+w*i) := by
  obtain ⟨_,_,hu⟩ := escape_finite hint hd hs F hf 0
  exact extend hint hd hu

end DecimalFixedPoint.Span
