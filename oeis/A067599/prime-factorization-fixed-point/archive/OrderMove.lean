import IndexBundle
import FewCover

/-! # Changing the reference index only at chosen primes -/

namespace DecimalFixedPoint.Span

open Finset Rays

variable {s : Series} {W P t u f m K : ℕ} {Z : Finset ℕ}

/-- At a hitting index t+u the base below is the inverse of 10^(s.step*u).
The modulus includes the denominator, also for factors of that denominator. -/
noncomputable def offsetOrder (s : Series) (t f : ℕ) : ℕ :=
  orderOf (-((s.c : ZMod (s.b*f))*10^(s.d+s.step*t)))

theorem offset_dvd (hint : ∀ i, s.b ∣ s.num i) (hx : f ∣ s.term (t+u)) (n : ℕ) :
    offsetOrder s t f ∣ n ↔ cycle s f ∣ u*n := by
  have hn := (Nat.dvd_div_iff_mul_dvd (hint _)).mp hx
  rw [← ZMod.natCast_eq_zero_iff, Series.num, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_add, ← add_assoc, pow_add, ← mul_assoc] at hn
  have h : (-((s.c : ZMod (s.b*f))*10^(s.d+s.step*t))) * 10^(s.step*u) = 1 := by
    rw [neg_mul,neg_eq_iff_eq_neg]
    exact eq_neg_of_add_eq_zero_left hn
  have he := congrArg (fun x => x^n) h
  rw [mul_pow,one_pow,← pow_mul,mul_assoc] at he
  rw [offsetOrder,orderOf_dvd_iff_pow_eq_one,cycles,← ZMod.natCast_eq_natCast_iff,
    Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  constructor
  · intro hh
    rwa [hh,one_mul] at he
  intro hh
  rwa [hh,mul_one] at he

/-- Retain the residues of v on the selected prime powers of W. Set all the
other residues to zero. A coincidence with any old index then controls the
whole period and bounds its selected prime powers. -/
theorem move_periods (hZ : Z.card ≤ K) (t P : ℕ) (hw : 0 < W) :
    ∃ u, W ∣ u*P^W ∧ ∀ z ∈ Z, ∀ m, m ∣ W → t+u ≡ z [MOD m] →
      m ∣ u ∧ ∀ q e : ℕ, q.Prime → q ∣ P → q^e ∣ m → q^e ∣ mass K := by
  obtain ⟨v,hv⟩ := anchor_periods hZ t hw
  let d (q : ℕ) := q^W
  let a (q : ℕ) := if q ∣ P then v else 0
  have hd : ∀ q ∈ W.primeFactors, d q ≠ 0 :=
    fun _ hq => (pow_pos (Nat.prime_of_mem_primeFactors hq).pos W).ne'
  have hc : Set.Pairwise (W.primeFactors : Set ℕ) (Function.onFun Nat.Coprime d) := by
    intro p hp q hq h
    exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr h).pow_left _).pow_right _
  let u := Nat.chineseRemainderOfFinset a d W.primeFactors hd hc
  have hu (q e : ℕ) (hq : q.Prime) (he : q^e ∣ W) :
      u.val ≡ a q [MOD q^e] := by
    rcases Nat.eq_zero_or_pos e with rfl|h
    · simp [Nat.ModEq,Nat.mod_one]
    have hq' := Nat.mem_primeFactors.mpr ⟨hq,(dvd_pow_self _ h.ne').trans he,hw.ne'⟩
    exact (u.property q hq').of_dvd (Nat.pow_dvd_pow q
      ((Nat.lt_pow_self hq.one_lt).le.trans (Nat.le_of_dvd hw he)))
  refine ⟨u.val,?_,?_⟩
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q e hq he
    by_cases hp : q ∣ P
    · exact dvd_mul_of_dvd_right ((Nat.pow_dvd_pow q
        ((Nat.lt_pow_self hq.one_lt).le.trans (Nat.le_of_dvd hw he))).trans
        (pow_dvd_pow_of_dvd hp W)) _
    have hh := hu q e hq he
    simp only [a,if_neg hp] at hh
    exact dvd_mul_of_dvd_left (Nat.modEq_zero_iff_dvd.mp hh) _
  intro z hz m hm h
  have inner (q e : ℕ) (hq : q.Prime) (hp : q ∣ P) (he : q^e ∣ m) :
      q^e ∣ u.val ∧ q^e ∣ mass K := by
    have hh := hu q e hq (he.trans hm)
    simp only [a,if_pos hp] at hh
    obtain ⟨hb,hl⟩ := hv z hz _ (he.trans hm) ((hh.symm.add_left t).trans (h.of_dvd he))
    exact ⟨((hh.dvd_iff (dvd_refl _)).mpr hb),hl⟩
  refine ⟨?_,fun q e hq hp he => (inner q e hq hp he).2⟩
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro q e hq he
  by_cases hp : q ∣ P
  · exact (inner q e hq hp he).1
  have hh := hu q e hq (he.trans hm)
  simp only [a,if_neg hp] at hh
  exact Nat.modEq_zero_iff_dvd.mp hh

end DecimalFixedPoint.Span
