import PairRough
import RayPermutations
import FactorBlocks

/-! # Long composite blocks starting at a term that passes the joint sieve -/

namespace DecimalFixedPoint.Span

open Rays

variable {s : Series} {L p t a b : ℕ}

private theorem separated (h : IntegralRay s) (hp : 10^(s.step*L) < p)
    (hab : a < b) (hb : b < L) (ha : p ∣ s.term (t+a)) (hb' : p ∣ s.term (t+b)) :
    False := by
  have hd : 0 < b-a := by omega
  have hx : p ∣ s.term (t+a+(b-a)) := by rwa [add_assoc,Nat.add_sub_of_le hab.le]
  have he := extract (k := b-a) ((Nat.dvd_div_iff_mul_dvd (h.dvd _)).mp ha)
    ((Nat.dvd_div_iff_mul_dvd (h.dvd _)).mp hx)
  have hl : 1 < 10^(s.step*(b-a)) :=
    one_lt_pow₀ (by decide) (Nat.mul_pos h.growth hd).ne'
  have hw := he.of_dvd (dvd_mul_left p s.b)
  have hu := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) ((Nat.modEq_iff_dvd' hl.le).mp hw.symm)
  have hv := Nat.pow_le_pow_right (by decide : 0 < 10)
    (Nat.mul_le_mul_left s.step (show b-a ≤ L by omega))
  omega

/-- For every block length, prime count and threshold, the sieve admits an
entire progression of block starts with that many large primes per term.
Each selected prime occurs at only one offset within each block. -/
theorem rough_blocks (s : Series) (hs : s = first ∨ s = second)
    (F : Finset ℕ) (hf : F.card ≤ 84864) (k N L : ℕ) :
    ∃ u v, 0 < v ∧ (∀ j, Free s F (u+v*j)) ∧
      ∀ a < L, ∃ S : Finset ℕ, k ≤ S.card ∧ ∀ p ∈ S, p.Prime ∧ N < p ∧
        ∀ j, ∀ b < L, (p ∣ s.term (u+v*j+b) ↔ a = b) := by
  have h : IntegralRay s := hs.elim (fun e => e.symm ▸ first_data) (fun e => e.symm ▸ second_data)
  have hc : 0 < s.c := by rcases hs with rfl | rfl <;> decide
  have hd : 0 < s.d := by rcases hs with rfl | rfl <;> decide
  obtain ⟨t,r,htr,hh⟩ := joint_pair s hs F hf
  have hr : 0 < r := by omega
  obtain ⟨i,w,hw,ha⟩ := prime_blocks h hc hd t hr k (max N (10^(s.step*L))) L
  refine ⟨t+r*i,r*w,Nat.mul_pos hr hw,?_,?_⟩
  · intro j
    rw [add_assoc,mul_assoc,← mul_add]
    exact hh _
  intro a hla
  obtain ⟨S,hS,hu⟩ := ha a hla
  refine ⟨S,hS,?_⟩
  intro p hp
  obtain ⟨hp',hn,hv⟩ := hu p hp
  obtain ⟨hn',hbig⟩ := max_lt_iff.mp hn
  refine ⟨hp',hn',?_⟩
  intro j b hlb
  rw [add_assoc t,mul_assoc,← mul_add]
  refine ⟨fun hb => ?_,by rintro rfl; exact hv j⟩
  rcases lt_trichotomy a b with hl | he | hl
  · exact (separated h hbig hl hlb (hv j) hb).elim
  · exact he
  · exact (separated h hbig hl hla hb (hv j)).elim

end DecimalFixedPoint.Span
