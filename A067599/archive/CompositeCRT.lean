import CompositePhase
import Mathlib.Tactic.Choose

/-! # Combining the local tests into one exact progression -/

namespace DecimalFixedPoint.Progression

open OeisA67599

private theorem product_equiv {a b : ℕ} {P : Finset ℕ} {v : ℕ → ℕ}
    (hc : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (v p).Coprime (v q)) :
    a ≡ b [MOD ∏ p ∈ P, v p] ↔ ∀ p ∈ P, a ≡ b [MOD v p] := by
  have co : P.toList.Pairwise (Function.onFun Nat.Coprime v) := by
    refine P.nodup_toList.pairwise_of_forall_ne ?_
    exact fun p hp q hq h => hc p (Finset.mem_toList.mp hp) q (Finset.mem_toList.mp hq) h
  have he := Nat.modEq_list_map_prod_iff (a := a) (b := b) co
  rw [← List.prod_toFinset _ P.nodup_toList, Finset.toList_toFinset] at he
  simpa only [Finset.mem_toList] using he

/-- For a fixed starting exponent j+1 the admissible nonnegative indices
along j+S*z form exactly one class modulo the product of the t p. -/
theorem composite_progression {m j S : ℕ} {P : Finset ℕ} {s t : ℕ → ℕ}
    (hB : m-10 = ∏ p ∈ P, p)
    (hp : ∀ p ∈ P, p.Prime) (h10 : ∀ p ∈ P, ¬p ∣ 10)
    (he : ∀ p ∈ P, p-1 = s p*t p)
    (hs : ∀ p ∈ P, s p ∣ S) (hc : ∀ p ∈ P, S.Coprime (t p))
    (ho : ∀ p ∈ P, t p ∣ orderOf (10 : ZMod p))
    (ht : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (t p).Coprime (t q))
    (hw : ∀ p ∈ P, ∃ w : ZMod p, (a m : ZMod p)*10^(j+1)*w^(s p)+1 = 0) :
    ∃ k < ∏ p ∈ P, t p, ∀ z : ℕ,
      fits m (j+S*z) ↔ z ≡ k [MOD ∏ p ∈ P, t p] := by
  choose! r hr hrr using fun p (h : p ∈ P) =>
    composite_local (hp p h) (h10 p h) (he p h) (hs p h) (hc p h) (ho p h) (hw p h)
  have hv : ∀ p ∈ P, t p ≠ 0 := fun p h => Nat.ne_zero_of_lt (hr p h)
  have hpair : Set.Pairwise (P : Set ℕ) (Function.onFun Nat.Coprime t) :=
    fun {p} h {q} h' => ht p h q h'
  let k := Nat.chineseRemainderOfFinset r t P hv hpair
  refine ⟨k,Nat.chineseRemainderOfFinset_lt_prod r t hv hpair,fun z => ?_⟩
  have hc' : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.Coprime q :=
    fun p h q h' => (Nat.coprime_primes (hp p h) (hp q h')).mpr
  rw [fits, show 10*a m*10^(j+S*z)+1 = a m*10^(j+1+S*z)+1 by ring, hB,
    ← Nat.modEq_zero_iff_dvd, product_equiv (v := fun x => x) hc', product_equiv ht]
  constructor
  · intro h p h'
    exact ((hrr p h' z).mp (Nat.modEq_zero_iff_dvd.mp (h p h'))).trans
      (k.property p h').symm
  · intro h p h'
    exact Nat.modEq_zero_iff_dvd.mpr ((hrr p h' z).mpr ((h p h').trans (k.property p h')))

end DecimalFixedPoint.Progression
