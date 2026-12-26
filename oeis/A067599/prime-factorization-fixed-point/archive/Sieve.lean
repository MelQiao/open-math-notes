import Wheel
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.Choose

/-!
# Simultaneous avoidance by the Chinese remainder theorem

A possible prime factor f forbids one class modulo some auxiliary prime p.
The bound on the number of such f for a fixed p leaves a free class at p.
-/

namespace DecimalFixedPoint.Span

variable {P : ℕ → ℕ → Prop} {p f : ℕ}

def rigid (P : ℕ → ℕ → Prop) (f p : ℕ) : Prop :=
  ∀ i j, P f i → P f j → i ≡ j [MOD p]

private theorem residue (P : ℕ → ℕ → Prop) (hp : p.Prime) :
    ∃ r, ∀ f, available p f → rigid P f p → ∀ i, P f i → ¬ i ≡ r [MOD p] := by
  classical
  let F := (Finset.range (10^13+1)).filter (available p)
  have hc : F.card < p := available_lt hp (fun _ hf => (Finset.mem_filter.mp hf).2)
  by_contra! h
  have hit (j : Fin p) : ∃ f : ↥F, rigid P f p ∧ ∃ i, P f i ∧ i ≡ j.val [MOD p] := by
    obtain ⟨f,hf,hr,i,hi,he⟩ := h j.val
    exact ⟨⟨f,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hf.2.1),hf⟩⟩,
      hr,i,hi,he⟩
  choose pick spec using hit
  have inj : Function.Injective pick := by
    intro a b hab
    obtain ⟨hr,i,hi,he⟩ := spec a
    have h' := spec b
    rw [← hab] at h'
    obtain ⟨j,hj,he'⟩ := h'.2
    have hu := he.symm.trans ((hr _ _ hi hj).trans he')
    exact Fin.ext ((Nat.mod_eq_of_lt a.isLt).symm.trans (Eq.trans hu (Nat.mod_eq_of_lt b.isLt)))
  have hcard := Fintype.card_le_of_injective pick inj
  rw [Fintype.card_fin,Fintype.card_coe] at hcard
  exact hc.not_ge hcard

theorem sieve (hstep : ∀ f i, Nat.Prime f → f ≤ 10^13 → P f i →
    ∃ p : ℕ, p.Prime ∧ available p f ∧ rigid P f p) :
    ∃ j w, 0 < w ∧ ∀ i f, Nat.Prime f → f ≤ 10^13 → ¬ P f (j+w*i) := by
  classical
  choose! r hr using fun p (hp : Nat.Prime p) => residue P hp
  let S := (Finset.range (10^13+1)).filter Nat.Prime
  have sp : ∀ p ∈ S, Nat.Prime p := fun _ h => (Finset.mem_filter.mp h).2
  obtain ⟨j,hj⟩ := Nat.chineseRemainderOfFinset r id S (fun p h => (sp p h).ne_zero)
    (fun p hp q hq hn => (Nat.coprime_primes (sp p hp) (sp q hq)).mpr hn)
  let w := ∏ p ∈ S, p
  have hw : 0 < w := Finset.prod_pos fun p h => (sp p h).pos
  refine ⟨j,w,hw,?_⟩
  intro i f hf hlim hi
  obtain ⟨p,hp,ha,hu⟩ := hstep _ _ hf hlim hi
  have h1 := hf.two_le
  have h2 := Nat.le_of_dvd (by omega : 0 < f-1) (large_p hp ha).2.1
  have hS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩
  have hd : p ∣ w := Finset.dvd_prod_of_mem (fun p => p) hS
  have he := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd i)).add_left j
  rw [add_zero] at he
  exact hr p hp f ha hu _ hi (he.trans (hj p hS))

end DecimalFixedPoint.Span
