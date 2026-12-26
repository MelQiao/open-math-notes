import Sieve
import FewCover

/-!
# Quotients having no small prime factors, on a full arithmetic progression

Use an index t with the gcd certificate at L. For a prime factor f of a term
at t+Li, the order of 10^step modulo f does not divide L. Choose a prime
power p^e witnessing this failure. The factor f can occur only in a single
class of i modulo p. The sieve chooses an index class avoiding all such f.
-/

namespace DecimalFixedPoint.Span

open Rays

variable {s : Series} {t L f i x y p e : ℕ}

private noncomputable def ord (s : Series) (f : ℕ) :=
  orderOf ((10 : ZMod f)^s.step)

private theorem ord_iff {k : ℕ} : ord s f ∣ k ↔ 10^(s.step*k) ≡ 1 [MOD f] := by
  rw [ord,orderOf_dvd_iff_pow_eq_one,← pow_mul,← ZMod.natCast_eq_natCast_iff]
  simp

private theorem ord_dvd (hint : ∀ j, s.b ∣ s.num j) (hd : 0 < s.d)
    (hf : f.Prime) (hh : f ∣ s.term i) : ord s f ∣ f-1 := by
  have h₀ := (Nat.dvd_div_iff_mul_dvd (hint i)).mp hh
  have hc : Nat.Coprime 10 f := by
    apply Nat.Coprime.coprime_dvd_right ((dvd_mul_left _ _).trans h₀)
    have hpos : 0 < s.d+s.step*i := by omega
    rw [Series.num,← Nat.sub_add_cancel hpos,pow_succ,← mul_assoc,add_comm]
    exact (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_one_right _)
  rw [ord_iff,← Nat.totient_prime hf,mul_comm s.step,pow_mul,← one_pow s.step]
  exact (Nat.ModEq.pow_totient hc).pow _

private theorem ord_misses (hint : ∀ j, s.b ∣ s.num j) (hd : 0 < s.d)
    (hb : 0 < s.b ∧ s.b ≤ 1572864) (hl : Nat.factorial 1572864 ∣ L)
    (hs : safe (s.term t) s.step L) (hf : f.Prime) (hh : f ∣ s.term (t+L*i)) :
    ¬ ord s f ∣ L := by
  have hbig : s.b < f := by
    by_contra! h
    obtain ⟨k,h₁,h₂,h₃⟩ := repeat_le hint hd hh hf.pos
    have hv := Nat.dvd_gcd hh h₃
    have hk := (Nat.dvd_factorial h₁ (h₂.trans (h.trans hb.2))).trans hl
    rw [(escape hint hs i k hk).gcd_eq_one,Nat.dvd_one] at hv
    exact hf.ne_one hv
  intro h
  have hu := ord_iff.mp h
  have hm := (((hu.pow i).mul_left (10^(s.d+s.step*t))).mul_left s.c).add_right 1
  rw [one_pow,mul_one,← pow_mul,mul_assoc s.step,← pow_add,add_assoc s.d,← mul_add] at hm
  have h₀ := (Nat.dvd_div_iff_mul_dvd (hint _)).mp hh
  have ht : f ∣ s.num t := (hm.dvd_iff (dvd_refl _)).mp ((dvd_mul_left _ _).trans h₀)
  rw [← Nat.mul_div_cancel' (hint t)] at ht
  have hh' := (hf.dvd_mul.mp ht).resolve_left (fun h => hbig.not_ge (Nat.le_of_dvd hb.1 h))
  exact hf.ne_one (hs f hh' hu)

private theorem rigid_le (hint : ∀ j, s.b ∣ s.num j) (hp : p.Prime)
    (he : p^e ∣ ord s f) (hn : ¬p^e ∣ L) (hxy : x ≤ y)
    (hx : f ∣ s.term (t+L*x)) (hy : f ∣ s.term (t+L*y)) : x ≡ y [MOD p] := by
  have h₀ := (Nat.dvd_div_iff_mul_dvd (hint _)).mp hx
  have h₁ : s.b*f ∣ s.num (t+L*x+L*(y-x)) := by
    rw [add_assoc,← mul_add,Nat.add_sub_of_le hxy]
    exact (Nat.dvd_div_iff_mul_dvd (hint _)).mp hy
  have hh : ord s f ∣ L*(y-x) := ord_iff.mpr ((extract h₀ h₁).of_dvd (dvd_mul_left _ _))
  rw [Nat.modEq_iff_dvd' hxy]
  by_contra h
  exact hn (((hp.coprime_iff_not_dvd.mpr h).pow_left e).dvd_of_dvd_mul_right (he.trans hh))

private theorem assign (hint : ∀ j, s.b ∣ s.num j) (hd : 0 < s.d)
    (hb : 0 < s.b ∧ s.b ≤ 1572864) (hl : Nat.factorial 1572864 ∣ L)
    (hs : safe (s.term t) s.step L) (hf : f.Prime) (hlim : f ≤ 10^13)
    (hh : f ∣ s.term (t+L*i)) :
    ∃ p : ℕ, p.Prime ∧ available p f ∧ rigid (fun g j => g ∣ s.term (t+L*j)) f p := by
  have hn := ord_misses hint hd hb hl hs hf hh
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hn
  push Not at hn
  obtain ⟨p,e,hp,he,hnd⟩ := hn
  have hbig : 1572864 < e*p := by
    by_contra! h
    exact hnd (((powers p e hp.pos).trans (Nat.factorial_dvd_factorial h)).trans hl)
  refine ⟨p,hp,⟨hf,hlim,e,he.trans (ord_dvd hint hd hf hh),hbig⟩,?_⟩
  intro x y hx hy
  rcases le_total x y with h | h
  · exact rigid_le hint hp he hnd h hx hy
  · exact (rigid_le hint hp he hnd h hy hx).symm

theorem rough (hl' : 0 < L) (hint : ∀ j, s.b ∣ s.num j) (hd : 0 < s.d)
    (hb : 0 < s.b ∧ s.b ≤ 1572864) (hl : Nat.factorial 1572864 ∣ L)
    (hs : safe (s.term t) s.step L) :
    ∃ r w, 0 < w ∧ ∀ i, Clean s (r+w*i) L ∧
      ∀ f, f ∣ s.term (r+w*i) → 1 < f → 10^13 < f := by
  obtain ⟨j,w,hw,hu⟩ := sieve (P := fun g i => g ∣ s.term (t+L*i))
    (fun _ _ => assign hint hd hb hl hs)
  refine ⟨t+L*j,L*w,Nat.mul_pos hl' hw,?_⟩
  intro i
  rw [add_assoc,mul_assoc,← mul_add]
  refine ⟨escape hint hs _,?_⟩
  intro f hf hpos
  by_contra! h
  exact hu i _ (Nat.minFac_prime (by omega : f ≠ 1)) ((Nat.minFac_le (by omega)).trans h)
    ((Nat.minFac_dvd f).trans hf)

end DecimalFixedPoint.Span
