import NinePrefix
import SameLength

/-! # Common divisors of the words at one length -/

namespace DecimalFixedPoint.Progression

open OeisA67599

variable {m n d z : ℕ}

/-- A large factor of the common integer cannot divide any of the
quotients, even if none of those quotients is prime. -/
theorem common_integer {G H : ℕ} (hf : fits m d)
    (he : G*a m = H+10*(m-10)) :
    (term m d).gcd (H*10^(d+1)+G) = (term m d).gcd (m-10) := by
  let B := m-10
  let C := H*10^(d+1)+G
  let q := term m d
  have h : G*(B*q) = B*10^(d+2)+C := by
    have hv : B*q = 10*a m*10^d+1 := Nat.mul_div_cancel' hf
    rw [hv,show G*(10*a m*10^d+1) = (G*a m)*10^(d+1)+G by ring,he]
    unfold C B
    ring
  have hd : B ∣ C := (Nat.dvd_add_iff_right (dvd_mul_right B (10^(d+2)))).mpr
    (h ▸ (dvd_mul_of_dvd_right (dvd_mul_right B q) G) : B ∣ B*10^(d+2)+C)
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left q C)
    have hw : q.gcd C ∣ G*(B*q) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left q C) _) _
    rw [h] at hw
    have hc : (q.gcd C).Coprime (10^(d+2)) :=
      (((coprime_word hf).symm.of_dvd_left (Nat.gcd_dvd_left q C)).of_dvd_right
        (dvd_mul_right 10 _)).pow_right _
    exact hc.dvd_of_dvd_mul_right ((Nat.dvd_add_iff_left (Nat.gcd_dvd_right q C)).mpr hw)
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left q B) ((Nat.gcd_dvd_right q B).trans hd)

private theorem small_coprime {u w : ℕ} (hu : 0 < u) (hl : u ≤ z)
    (hw : ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ w) : u.Coprime w := by
  exact Nat.coprime_of_dvd (fun p hp hd => hw p hp ((Nat.le_of_dvd hu hd).trans hl))

/-- At equal lengths the numerators have precisely the common
denominator factor U. The two proposed fixed points have gcd G. -/
theorem joint_row {G U l r P T c : ℕ}
    (hm : fits m d) (hn : fits n d)
    (hl : a m = c+10*l) (hr : a n = c+10*r) (hlt : l < r)
    (hm' : m = G*l) (hn' : n = G*r)
    (hp : m-10 = U*P) (ht : n-10 = U*T)
    (hlr : l.Coprime r) (hpt : P.Coprime T)
    (hl₀ : 0 < l) (hr₁ : r ≤ z) (hp₀ : 0 < P) (hp₁ : P ≤ z)
    (ht₀ : 0 < T) (ht₁ : T ≤ z)
    (hs : ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ term m d)
    (hs' : ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ term n d) :
    (term m d).Coprime (term n d) ∧
    Nat.gcd (10*a m*10^d+1) (10*a n*10^d+1) = U ∧
    Nat.gcd (m*term m d) (n*term n d) = G := by
  have hq := same_length_coprime hm hn hl hr hlt (by omega : r ≤ l+z) hs
  have h₁ : (P*term m d).Coprime (T*term n d) := by
    rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
    exact ⟨⟨hpt,small_coprime hp₀ hp₁ hs'⟩,⟨(small_coprime ht₀ ht₁ hs).symm,hq⟩⟩
  have h₂ : (l*term m d).Coprime (r*term n d) := by
    rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
    exact ⟨⟨hlr,small_coprime hl₀ (by omega) hs'⟩,
      ⟨(small_coprime (by omega) hr₁ hs).symm,hq⟩⟩
  refine ⟨hq, ?_, ?_⟩
  · have he : (m-10)*term m d = 10*a m*10^d+1 := Nat.mul_div_cancel' hm
    have he' : (n-10)*term n d = 10*a n*10^d+1 := Nat.mul_div_cancel' hn
    rw [← he,← he',hp,ht,mul_assoc,mul_assoc U T,Nat.gcd_mul_left,h₁.gcd_eq_one,mul_one]
  · have hu : m*term m d = G*(l*term m d) := by rw [← mul_assoc,← hm']
    have hv : n*term n d = G*(r*term n d) := by rw [← mul_assoc,← hn']
    rw [hu,hv,Nat.gcd_mul_left,h₂.gcd_eq_one,mul_one]

end DecimalFixedPoint.Progression
