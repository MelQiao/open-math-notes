import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Periodic proper divisors of three candidate families

A row (w, r, f) certifies a divisor f for every index t = r mod w.
The third family is from Open Math Agents R2, hypothesis R2.H1.
https://github.com/lefttosolve2/open-math-agents/pull/24773
-/

namespace DecimalFixedPoint.Rays

structure Series where
  c : ℕ
  b : ℕ
  d : ℕ
  step : ℕ

def Series.num (s : Series) (t : ℕ) := s.c * 10^(s.d + s.step*t) + 1
def Series.term (s : Series) (t : ℕ) := s.num t / s.b

structure Row where
  w : ℕ
  r : ℕ
  f : ℕ

private def power (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | k+1, e => ((power n k (e/16))^16 * 10^(e%16)) % n

private theorem power_eq (n k e : ℕ) (he : e < 16^k) :
    power n k e = 10^e % n := by
  induction k generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    subst e
    simp [power]
  | succ k ih =>
    have hd : e/16 < 16^k := by
      rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
      exact he
    rw [power, ih _ hd]
    have hm : 10^(e/16) % n ≡ 10^(e/16) [MOD n] := Nat.mod_modEq _ _
    have ht := (hm.pow 16).mul_right (10^(e%16))
    rw [← pow_mul, ← pow_add, Nat.div_add_mod'] at ht
    exact ht

def cert (s : Series) (x : Row) : Bool :=
  let m := s.b*x.f
  decide (1 < x.f ∧ 12 ≤ s.d ∧ m ≤ s.c*10^12 ∧ s.d+s.step*x.r < 16^10 ∧
    s.step*x.w < 16^10 ∧
    (s.c*power m 10 (s.d+s.step*x.r)+1) % m = 0 ∧
    power m 10 (s.step*x.w) = 1 % m)

/-- Checking one small modulus at the start and one over the step
certifies a proper divisor at every matching index. -/
theorem ray {s : Series} {x : Row} (h : cert s x = true)
    {t : ℕ} (ht : t % x.w = x.r) :
    x.f ∣ s.term t ∧ ¬(s.term t).Prime := by
  unfold cert at h
  dsimp only at h
  rw [decide_eq_true_eq] at h
  obtain ⟨hf,hd,hl,hi,hk,hst,hstep⟩ := h
  rw [power_eq _ _ _ hi] at hst
  rw [power_eq _ _ _ hk] at hstep
  have h0 : s.num x.r ≡ 0 [MOD s.b*x.f] := by
    have hv := ((Nat.mod_modEq (10^(s.d+s.step*x.r)) (s.b*x.f)).mul_left s.c).add_right 1
    exact hv.symm.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hst))
  have hp : 10^(s.step*x.w) ≡ 1 [MOD s.b*x.f] := hstep
  have hr := (hp.pow (t/x.w)).mul_left (10^(s.d+s.step*x.r))
  have he : s.d+s.step*x.r+s.step*x.w*(t/x.w) = s.d+s.step*t := by
    rw [add_assoc, mul_assoc, ← mul_add, ← ht, Nat.mod_add_div]
  rw [← pow_mul, ← pow_add, he, one_pow, mul_one] at hr
  have hv : s.b*x.f ∣ s.num t :=
    Nat.modEq_zero_iff_dvd.mp (((hr.mul_left s.c).add_right 1).trans h0)
  have hb := dvd_trans (dvd_mul_right _ _) hv
  have hx : x.f ∣ s.term t := (Nat.dvd_div_iff_mul_dvd hb).mpr hv
  have hlt : x.f < s.term t := by
    apply Nat.lt_of_mul_lt_mul_left (a := s.b)
    rw [Series.term, Nat.mul_div_cancel' hb, Series.num]
    exact Nat.lt_succ_of_le (hl.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 10) (hd.trans (Nat.le_add_right _ _)))))
  refine ⟨hx,fun hprime => ?_⟩
  rcases hprime.eq_one_or_self_of_dvd _ hx with h | h <;> omega

def keep (xs : List Row) (t : ℕ) : Bool := xs.all fun x => t % x.w != x.r

theorem necessary {s : Series} {M : ℕ} {xs : List Row}
    (h : (xs.all fun x => cert s x && decide (x.w ∣ M)) = true)
    {t : ℕ} (hp : (s.term t).Prime) : keep xs (t%M) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have hrow := List.all_eq_true.mp h x hx
  rw [Bool.and_eq_true,decide_eq_true_eq] at hrow
  obtain ⟨hc,hm⟩ := hrow
  simp only [bne_iff_ne, Nat.mod_mod_of_dvd _ hm]
  exact fun he => (ray hc he).2 hp

private def count (xs : List Row) : ℕ → ℕ
  | 0 => 0
  | n+1 => count xs n + (if keep xs n then 1 else 0)

private theorem count_eq (xs : List Row) (n : ℕ) :
    ((Finset.range n).filter fun t => keep xs t).card = count xs n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, count]
    have : n ∉ ((Finset.range n).filter fun t => keep xs t) := by simp
    split <;> simp_all

def first : Series := ⟨370,2177,666,930⟩
def second : Series := ⟨740,2391,136,199⟩
def third : Series := ⟨35730,83339,12460,83338⟩

-- Certificates
def firstRows : List Row := [
  ⟨7,5,7⟩, ⟨8,1,17⟩, ⟨13,3,157⟩, ⟨13,7,53⟩,
  ⟨14,7,29⟩, ⟨16,6,97⟩, ⟨18,11,109⟩, ⟨56,24,113⟩,
  ⟨91,67,911⟩, ⟨312,158,1873⟩, ⟨336,251,2017⟩]

theorem first_sieve {t : ℕ} (hp : (first.term t).Prime) :
    keep firstRows (t%13104) = true :=
  necessary (by decide +kernel) hp

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem first_count :
    ((Finset.range 13104).filter fun t => keep firstRows t).card = 6452 := by
  rw [count_eq]
  decide +kernel

def secondRows : List Row := [
  ⟨6,0,7⟩, ⟨6,2,13⟩, ⟨8,5,73⟩, ⟨15,8,31⟩,
  ⟨16,6,17⟩, ⟨22,13,23⟩, ⟨28,19,29⟩, ⟨30,5,211⟩,
  ⟨33,8,67⟩, ⟨60,47,61⟩, ⟨110,2,331⟩, ⟨112,2,113⟩,
  ⟨154,91,463⟩, ⟨264,83,2377⟩, ⟨440,78,881⟩, ⟨770,699,3851⟩]

theorem second_sieve {t : ℕ} (hp : (second.term t).Prime) :
    keep secondRows (t%18480) = true :=
  necessary (by decide +kernel) hp

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem second_count :
    ((Finset.range 18480).filter fun t => keep secondRows t).card = 7081 := by
  rw [count_eq]
  decide +kernel

def thirdRows : List Row := [
  ⟨8,0,17⟩, ⟨9,7,19⟩, ⟨11,0,23⟩, ⟨30,24,61⟩,
  ⟨54,12,109⟩, ⟨90,75,181⟩, ⟨99,17,199⟩, ⟨132,49,16369⟩,
  ⟨220,155,881⟩, ⟨495,372,991⟩, ⟨1485,877,2971⟩, ⟨2376,1275,19009⟩]

theorem third_sieve {t : ℕ} (hp : (third.term t).Prime) :
    keep thirdRows (t%11880) = true :=
  necessary (by decide +kernel) hp

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem third_count :
    ((Finset.range 11880).filter fun t => keep thirdRows t).card = 7653 := by
  rw [count_eq]
  decide +kernel

/-- In R2.H1, the term at index 2 and the entire ray from it have divisor 5843. -/
theorem third_ray {t : ℕ} (ht : t % 2921 = 2) :
    5843 ∣ third.term t ∧ ¬(third.term t).Prime :=
  ray (s := third) (x := ⟨2921,2,5843⟩) (by decide +kernel) ht

theorem third_min {t : ℕ} (hp : (third.term t).Prime) : 3 ≤ t := by
  by_contra! h
  have hd : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases hd with rfl | rfl | rfl
  · exact (ray (s := third) (x := ⟨8,0,17⟩) (by decide +kernel) (t := 0) (by decide)).2 hp
  · exact (ray (s := third) (x := ⟨3593,1,7187⟩) (by decide +kernel) (t := 1) (by decide)).2 hp
  · exact (third_ray (t := 2) (by decide)).2 hp

end DecimalFixedPoint.Rays
