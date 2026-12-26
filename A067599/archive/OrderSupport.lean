import OrderMove
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # A fixed choice of primes, one per factor of the reference term -/

namespace DecimalFixedPoint.Span

open Finset Rays

variable {s : Series} {K t P : ℕ}

def critical (s : Series) (K f q : ℕ) : Prop :=
  q.Prime ∧ ∃ e : ℕ, q^e ∣ cycle s f ∧ ¬ q^e ∣ mass K

structure Support (s : Series) (t K P : ℕ) : Prop where
  pos : 0 < P
  small : P ≤ s.term t
  few : P.primeFactors.card ≤ (s.term t).primeFactors.card
  selects : ∀ f : ℕ, f.Prime → f ∣ s.term t → ∃ q, q ∣ P ∧ critical s K f q
  used : ∀ q : ℕ, q.Prime → q ∣ P → ∃ f : ℕ, f.Prime ∧ f ∣ s.term t ∧ critical s K f q

theorem critical_bound {f q : ℕ} (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d)
    (hf : f.Prime) (ht : f ∣ s.term t) (hc : critical s K f q) :
    ∃ e : ℕ, q^e ≤ f ∧ K < e*(q-1) := by
  obtain ⟨hq,e,he,hn⟩ := hc
  obtain ⟨k,hk,hf',hu⟩ := repeat_le hint hd ht hf.pos
  have hck := cycles.mpr (extract (s:=s) (f:=f) (t:=t) (k:=k)
    ((Nat.dvd_div_iff_mul_dvd (hint t)).mp ht)
    ((Nat.dvd_div_iff_mul_dvd (hint _)).mp hu))
  exact ⟨e,(Nat.le_of_dvd hk (he.trans hck)).trans hf',
    lt_of_not_ge fun h => hn (mass_inclusive hq h)⟩

theorem term_ne_zero (hint : ∀ i, s.b ∣ s.num i) (t : ℕ) : s.term t ≠ 0 := by
  intro h
  have hn : 0 < s.num t := Nat.succ_pos _
  exact hn.ne' (by rw [← Nat.mul_div_cancel' (hint t),show s.num t / s.b = 0 from h,mul_zero])

theorem select_support (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d)
    (hs : safe (s.term t) s.step (mass K)) : ∃ P, Support s t K P := by
  let T := (s.term t).primeFactors
  have choose_one (f : ℕ) (h : f ∈ T) : ∃ q, critical s K f q := by
    have hh : ¬ cycle s f ∣ mass K := fun hu => (Nat.prime_of_mem_primeFactors h).one_lt.ne'
      (hs _ (Nat.dvd_of_mem_primeFactors h) ((cycles.mp hu).of_dvd (dvd_mul_left _ _)))
    rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hh
    push Not at hh
    obtain ⟨q,e,hq,he,hn⟩ := hh
    exact ⟨q,hq,e,he,hn⟩
  choose! q hq using choose_one
  have inside (p) (hp : p.Prime) (h : p ∣ ∏ f ∈ T, q f) : p ∈ T.image q := by
    obtain ⟨f,hf,he⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff q).mp h
    exact mem_image.mpr ⟨f,hf,((Nat.prime_dvd_prime_iff_eq hp (hq f hf).1).mp he).symm⟩
  refine ⟨∏ f ∈ T, q f,prod_pos fun f h => (hq f h).1.pos,?_,?_,?_,?_⟩
  · refine le_trans (b := ∏ f ∈ T, f) (prod_le_prod (fun _ _ => Nat.zero_le _) ?_)
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (term_ne_zero hint t)) (Nat.prod_primeFactors_dvd _))
    intro f h
    obtain ⟨e,he,hu⟩ := critical_bound hint hd (Nat.prime_of_mem_primeFactors h)
      (Nat.dvd_of_mem_primeFactors h) (hq f h)
    have hn : e ≠ 0 := by intro h0; simp [h0] at hu
    exact (le_self_pow₀ (hq f h).1.pos hn).trans he
  · exact (card_le_card fun p hp => inside p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)).trans card_image_le
  · intro f hf ht
    have h : f ∈ T := Nat.mem_primeFactors.mpr ⟨hf,ht,term_ne_zero hint t⟩
    exact ⟨q f,dvd_prod_of_mem q h,hq f h⟩
  intro p hp h
  obtain ⟨f,hf,rfl⟩ := mem_image.mp (inside _ hp h)
  exact ⟨f,Nat.prime_of_mem_primeFactors hf,Nat.dvd_of_mem_primeFactors hf,hq f hf⟩

end DecimalFixedPoint.Span
