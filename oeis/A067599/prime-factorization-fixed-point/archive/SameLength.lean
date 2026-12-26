import SiftPeriods
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Several prefixes with the same length of final prime

On fixing the part preceding the last prime of a prefix, its word is
C + 10*l. A common divisor at the same length must divide the difference
between the two l's. The parts of the half-periods supported on large
primes can be prescribed separately.
-/

namespace DecimalFixedPoint.Progression

open OeisA67599

theorem common_difference {m n d f e : ℕ} (hm : fits m d) (hn : fits n d)
    (he : a n = a m+10*e) (hf : f ∣ term m d) (hf' : f ∣ term n d) :
    f ∣ e := by
  have hc : f.Coprime 10 :=
    ((coprime_word hm).symm.of_dvd_left hf).of_dvd_right (dvd_mul_right _ _)
  have ha : f ∣ 10*a m*10^d+1 := by
    rw [← Nat.mul_div_cancel' hm]
    exact dvd_mul_of_dvd_right hf _
  have hb : f ∣ (10*a m*10^d+1)+10^(d+2)*e := by
    rw [show (10*a m*10^d+1)+10^(d+2)*e = 10*a n*10^d+1 by rw [he]; ring,
      ← Nat.mul_div_cancel' hn]
    exact dvd_mul_of_dvd_right hf' _
  exact (hc.pow_right (d+2)).dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right ha).mpr hb)

theorem same_length_coprime {m n d c l r y : ℕ} (hm : fits m d) (hn : fits n d)
    (hl : a m = c+10*l) (hr : a n = c+10*r) (hlt : l < r) (hgap : r ≤ l+y)
    (hs : ∀ p : ℕ, p.Prime → p ≤ y → ¬ p ∣ term m d) :
    (term m d).Coprime (term n d) := by
  apply Nat.coprime_of_dvd
  intro p hp hf hf'
  have h := common_difference (e := r-l) hm hn (by omega) hf hf'
  exact hs p hp ((Nat.le_of_dvd (by omega : 0 < r-l) h).trans (by omega)) hf

theorem large_parts_coprime {G l r v w y : ℕ} (hy : 11 ≤ y)
    (hlt : l < r) (hgap : r ≤ l+y) (hv : v ∣ G*l-11) (hw : w ∣ G*r-11)
    (hgl : 11 ≤ G*l) (hs : ∀ p : ℕ, p.Prime → p ∣ v → y < p) :
    v.Coprime w := by
  apply Nat.coprime_of_dvd
  intro p hp hpv hpw
  have hl := hpv.trans hv
  have hr := hpw.trans hw
  have hb := hs p hp hpv
  have h : p ∣ G*(r-l) := by
    rw [Nat.mul_sub, show G*r-G*l = G*r-11-(G*l-11) by omega]
    exact Nat.dvd_sub hr hl
  rcases hp.dvd_mul.mp h with hg|he
  · have hd := Nat.dvd_sub (dvd_mul_of_dvd_left hg l) hl
    rw [show G*l-(G*l-11) = 11 by omega] at hd
    exact (Nat.le_of_dvd (by decide : 0 < 11) hd).not_gt (by omega)
  · exact (Nat.le_of_dvd (by omega : 0 < r-l) he).not_gt (by omega)

/-- The shared phase modulo R already agrees with each of the small parts u.
A single progression then satisfies all the full congruences. -/
theorem common_phase {s : Finset ℕ} {j u v : ℕ → ℕ} {R b : ℕ} (hR : R ≠ 0)
    (hv : ∀ i ∈ s, v i ≠ 0) (hu : ∀ i ∈ s, u i ∣ R)
    (hc : ∀ i ∈ s, R.Coprime (v i))
    (hp : ∀ i ∈ s, ∀ l ∈ s, i ≠ l → (v i).Coprime (v l))
    (hb : ∀ i ∈ s, b ≡ j i [MOD u i]) :
    ∃ z : ℕ, z < R*(∏ i ∈ s, v i) ∧ ∀ t : ℕ,
      let J := z+t*(R*(∏ i ∈ s, v i))
      J ≡ b [MOD R] ∧ ∀ i ∈ s, J ≡ j i [MOD u i*v i] := by
  have hvv : Set.Pairwise (s : Set ℕ) (fun i l => (v i).Coprime (v l)) :=
    fun {i} hi {l} hl h => hp i hi l hl h
  let a := Nat.chineseRemainderOfFinset j v s hv hvv
  have hprod := Nat.coprime_prod_right_iff.mpr hc
  let x := Nat.chineseRemainder hprod b a
  refine ⟨x, Nat.chineseRemainder_lt_mul hprod b a hR
    (Finset.prod_ne_zero_iff.mpr hv), ?_⟩
  intro t
  let J := x.val+t*(R*(∏ i ∈ s, v i))
  have ht : J ≡ x [MOD R*(∏ i ∈ s, v i)] :=
    Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  have h1 := (ht.of_dvd (dvd_mul_right _ _)).trans x.property.1
  have h2 := (ht.of_dvd (dvd_mul_left _ _)).trans x.property.2
  refine ⟨h1, ?_⟩
  intro i hi
  exact (Nat.modEq_and_modEq_iff_modEq_mul ((hc i hi).of_dvd_left (hu i hi))).mp
    ⟨(h1.of_dvd (hu i hi)).trans (hb i hi),
      (h2.of_dvd (Finset.dvd_prod_of_mem v hi)).trans (a.property i hi)⟩

end DecimalFixedPoint.Progression
