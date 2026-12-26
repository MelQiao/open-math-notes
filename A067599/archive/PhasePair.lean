import PhaseChoice
import Mass37
import Mass74

/-! # No finite table with prime power periods covers either two-prime family -/

namespace DecimalFixedPoint.Span

open Rays

set_option exponentiation.threshold 2500
set_option maxRecDepth 8192

theorem first_split : splitClean first 233233 :=
  split37 mass37 (by decide) (dvd_refl _) bounds37

theorem second_split : splitClean second 2 :=
  split74 mass74 (by decide) (dvd_refl _)
    (fun _ _ h => (Nat.le_of_dvd (by decide) h).trans (by decide))

/-- No bounds on the size of F or the primes and exponents in the periods. -/
theorem prime_power_periods (s : Series) (hs : s = first ∨ s = second) (F : Finset ℕ) :
    ∃ r w, 0 < w ∧ ∀ i, ∀ f ∈ F, 1 < f →
      (∃ p e : ℕ, p.Prime ∧ cycle s f = p^e) → ¬ f ∣ s.term (r+w*i) := by
  suffices h : ∃ P, splitClean s P ∧ (∀ j, s.b ∣ s.num j) ∧ 0 < s.d by
    obtain ⟨P,hp,hi,hd⟩ := h
    obtain ⟨r,w,hw,hr⟩ := hp.table hi hd F
    refine ⟨r,w,hw,?_⟩
    rintro i f hf h₁ ⟨p,e,hp,he⟩
    exact hr i f hf h₁ (by rw [he]; exact power_separated hp)
  rcases hs with rfl|rfl
  · exact ⟨_,first_split,first_integral,by decide⟩
  exact ⟨_,second_split,second_integral,by decide⟩

#print axioms first_split
#print axioms second_split
#print axioms prime_power_periods

end DecimalFixedPoint.Span
