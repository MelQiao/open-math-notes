import Rays
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Fintype.Card

/-! # Exact prime-power periods of quotients in geometric families -/

namespace DecimalFixedPoint.Rays

structure IntegralRay (s : Series) : Prop where
  den : 0 < s.b
  growth : 0 < s.step
  start : s.b ∣ s.num 0
  step : 10^s.step ≡ 1 [MOD s.b]

/-- Every residue is attained on exactly one congruence class of indices. -/
def Full (s : Series) (w : ℕ) : Prop :=
  ∀ r, ∃! a : ℕ, a < w ∧ ∀ i : ℕ, (s.term i ≡ r [MOD w] ↔ i ≡ a [MOD w])

variable {s : Series} {p δ w : ℕ}

theorem IntegralRay.dvd (h : IntegralRay s) (i : ℕ) : s.b ∣ s.num i := by
  have hb := h.start
  rw [Series.num,mul_zero,add_zero] at hb
  have ht := (((h.step.pow i).mul_left (10^s.d)).mul_left s.c).add_right 1
  rw [← pow_mul,← pow_add,one_pow,mul_one] at ht
  exact (ht.dvd_iff (dvd_refl s.b)).mpr hb

private theorem difference (h : IntegralRay s) (i n : ℕ) :
    s.b * (s.term (i+n)-s.term i) =
      (s.c*10^(s.d+s.step*i)) * ((10^s.step)^n-1) := by
  rw [Nat.mul_sub,Series.term,Series.term,Nat.mul_div_cancel' (h.dvd _),
    Nat.mul_div_cancel' (h.dvd _),Series.num,Series.num,Nat.add_sub_add_right,
    mul_add,← add_assoc,pow_add,pow_mul,Nat.mul_sub,mul_one,mul_assoc]

private theorem no_factor (hp : p.Prime) {m x : ℕ} (h : p ∣ m) (hm : m ∣ x+1) :
    ¬ p ∣ x := by
  intro hd
  have hv := Nat.dvd_sub (h.trans hm) hd
  rw [Nat.add_sub_cancel_left] at hv
  exact hp.not_dvd_one hv

/-- The difference of the terms acquires exactly as many extra factors of p
as the step has beyond the denominator. -/
theorem IntegralRay.lift (h : IntegralRay s) (hp : p.Prime) (ho : Odd p) (hd : p ∣ s.b)
    (hv : padicValNat p (10^s.step-1) = padicValNat p s.b + δ)
    (i : ℕ) {n : ℕ} (hn : n ≠ 0) :
    s.term i < s.term (i+n) ∧
      padicValNat p (s.term (i+n)-s.term i) = padicValNat p n + δ := by
  let : Fact p.Prime := ⟨hp⟩
  have hx : 1 < 10^s.step := one_lt_pow₀ (by decide) h.growth.ne'
  have hd' : p ∣ 10^s.step-1 :=
    hd.trans ((Nat.modEq_iff_dvd' hx.le).mp h.step.symm)
  have hx' : ¬p ∣ 10^s.step := by
    intro ht
    have he := Nat.dvd_sub ht hd'
    rw [Nat.sub_sub_self hx.le] at he
    exact hp.not_dvd_one he
  have hu : ¬ p ∣ s.c*10^(s.d+s.step*i) :=
    no_factor hp hd (h.dvd i)
  have ha : s.c*10^(s.d+s.step*i) ≠ 0 := fun e => hu (by rw [e]; exact dvd_zero _)
  have hb : (10^s.step)^n-1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hx hn)
  have he := difference h i n
  have hlt : 0 < s.term (i+n)-s.term i := by
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle,mul_zero] at he
    exact mul_ne_zero ha hb he.symm
  refine ⟨by omega, ?_⟩
  have hxv := padicValNat.pow_sub_pow ho hx hd' hx' hn
  rw [one_pow] at hxv
  have hs := congrArg (padicValNat p) he
  rw [padicValNat.mul h.den.ne' hlt.ne',padicValNat.mul ha hb,
    padicValNat.eq_zero_of_not_dvd hu,hxv,hv] at hs
  omega

theorem IntegralRay.congruence (h : IntegralRay s) (hp : p.Prime) (ho : Odd p) (hd : p ∣ s.b)
    (hv : padicValNat p (10^s.step-1) = padicValNat p s.b + δ) (k i j : ℕ) :
    s.term i ≡ s.term j [MOD p^(k+δ)] ↔ i ≡ j [MOD p^k] := by
  let : Fact p.Prime := ⟨hp⟩
  have forward (a b : ℕ) (hab : a < b) :
      s.term a ≡ s.term b [MOD p^(k+δ)] ↔ a ≡ b [MOD p^k] := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hab.le
    have hn : n ≠ 0 := by omega
    obtain ⟨ht,he⟩ := h.lift hp ho hd hv a hn
    rw [Nat.modEq_iff_dvd' ht.le,Nat.modEq_iff_dvd' hab.le,Nat.add_sub_cancel_left,
      padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt ht),padicValNat_dvd_iff_le hn,he]
    omega
  rcases lt_trichotomy i j with hlt|rfl|hgt
  · exact forward _ _ hlt
  · exact iff_of_true (Nat.ModEq.refl _) (Nat.ModEq.refl _)
  · exact ⟨fun e => ((forward _ _ hgt).mp e.symm).symm,
      fun e => ((forward _ _ hgt).mpr e.symm).symm⟩

theorem full_of_congruence (hw : 0 < w)
    (h : ∀ i j : ℕ, s.term i ≡ s.term j [MOD w] ↔ i ≡ j [MOD w]) :
    Full s w := by
  let f : Fin w → Fin w := fun x => ⟨s.term x.val % w,Nat.mod_lt _ hw⟩
  have hf : Function.Injective f := by
    intro a b he
    have ht : s.term a.val ≡ s.term b.val [MOD w] := congrArg Fin.val he
    exact Fin.ext (((h _ _).mp ht).eq_of_lt_of_lt a.isLt b.isLt)
  intro r
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hf ⟨r%w,Nat.mod_lt _ hw⟩
  have hval : s.term a.val ≡ r [MOD w] := congrArg Fin.val ha
  refine ⟨a.val,⟨a.isLt,fun i => ?_⟩,?_⟩
  · exact ⟨fun e => (h _ _).mp (e.trans hval.symm),
      fun e => ((h _ _).mpr e).trans hval⟩
  · rintro b ⟨hb,he⟩
    exact ((he a.val).mp hval).symm.eq_of_lt_of_lt hb a.isLt

end DecimalFixedPoint.Rays
