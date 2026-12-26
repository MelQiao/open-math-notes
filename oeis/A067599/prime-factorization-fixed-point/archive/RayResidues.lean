import RayPermutations

/-! # Exact residue classes giving divisibility by primes in the denominators -/

namespace DecimalFixedPoint.Rays

private theorem divisor_class {s : Series} {p r : ℕ}
    (hc : cert s ⟨p,r,p⟩ = true) (hr : r < p)
    (h : ∀ i j, s.term i ≡ s.term j [MOD p] ↔ i ≡ j [MOD p]) (i : ℕ) :
    p ∣ s.term i ↔ i % p = r := by
  have hd : p ∣ s.term r := (ray hc (t := r) (Nat.mod_eq_of_lt hr)).1
  have hz := Nat.modEq_zero_iff_dvd.mpr hd
  rw [← Nat.modEq_zero_iff_dvd]
  have hh : (s.term i ≡ 0 [MOD p]) ↔ s.term i ≡ s.term r [MOD p] :=
    ⟨fun e => e.trans hz.symm,fun e => e.trans hz⟩
  rw [hh,h i r,Nat.ModEq,Nat.mod_eq_of_lt hr]

theorem first_7 (i : ℕ) : 7 ∣ first.term i ↔ i % 7 = 5 :=
  divisor_class (by decide +kernel) (by decide) (first_mod_7 1) i

theorem first_49 (i : ℕ) : 49 ∣ first.term i ↔ i % 49 = 40 :=
  divisor_class (by decide +kernel) (by decide) (first_mod_7 2) i

theorem first_311 (i : ℕ) : 311 ∣ first.term i ↔ i % 311 = 93 :=
  divisor_class (by decide +kernel) (by decide) (first_mod_311 1) i

theorem second_797 (i : ℕ) : 797 ∣ second.term i ↔ i % 797 = 529 :=
  divisor_class (by decide +kernel) (by decide) (second_mod_797 1) i

theorem third_83339 (i : ℕ) : 83339 ∣ third.term i ↔ i % 83339 = 14268 :=
  divisor_class (by decide +kernel) (by decide) (third_mod_83339 1) i

#print axioms first_49
#print axioms first_311
#print axioms second_797
#print axioms third_83339

end DecimalFixedPoint.Rays

