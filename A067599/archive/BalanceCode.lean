import BalanceData
import Reduction

/-! # Reading all the primes of common width at the end of the original encoding -/

namespace DecimalFixedPoint.Balance

open OeisA67599

/-- The ascending list is appended with exponent one after the cofactor m. -/
structure Last (m X : ℕ) (l : List ℕ) : Prop where
  cofactor : 2 ≤ m
  sorted : l.Pairwise (· < ·)
  primes : ∀ p ∈ l, p.Prime
  width : ∀ p ∈ l, shift p = X
  before : ∀ q ∈ l, ∀ p ∈ m.primeFactors, p < q

variable {m X p q : ℕ} {l : List ℕ}

private theorem fold_lower (l : List ℕ) (k : ℕ) : k ≤ l.foldl concatenateNats k := by
  induction l generalizing k with
  | nil => exact le_rfl
  | cons p l ih =>
    apply le_trans _ (ih (concatenateNats k p))
    exact le_trans (Nat.le_mul_of_pos_right k (shift_pos p)) (Nat.le_add_right _ _)

theorem code_lower (hm : 2 ≤ m) : 21 ≤ a m := by
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpm,by omega⟩
  have hmem' : p ∈ m.primeFactorsList.dedup := List.mem_dedup.mpr
    (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hmem)
  simp only [a, if_neg (not_lt.mpr hm),Nat.primeFactorsList_count_eq]
  generalize he : m.primeFactorsList.dedup = l at hmem' ⊢
  cases l with
  | nil => simp at hmem'
  | cons r l =>
    have hr : r ∈ m.primeFactors := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr
      (List.mem_dedup.mp (by rw [he];exact List.mem_cons_self))
    have hr' := (Nat.prime_of_mem_primeFactors hr).two_le
    have hv := exponent_pos hm hr
    have hw : 10 ≤ shift (m.factorization r) := by
      have hd := (Nat.lt_digits_length_iff (b := 10) (k := 0) (by decide)
        (m.factorization r)).mpr hv
      exact Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ _)
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.foldl_cons]
    apply le_trans _ (fold_lower _ _)
    change 21 ≤ (0*shift r+r)*shift (m.factorization r) + m.factorization r
    simp only [zero_mul,zero_add]
    exact Nat.add_le_add (Nat.mul_le_mul hr' hw) hv

theorem Last.tail (h : Last m X (p::l)) : Last (m*p) X l := by
  have hp := h.primes p List.mem_cons_self
  have hm := h.cofactor
  obtain ⟨ho,hl⟩ := List.pairwise_cons.mp h.sorted
  refine ⟨hm.trans (Nat.le_mul_of_pos_right _ hp.pos),hl,
    fun _ hi => h.primes _ (List.mem_cons_of_mem _ hi),
    fun _ hi => h.width _ (List.mem_cons_of_mem _ hi),?_⟩
  intro r hr s hs
  rw [Nat.primeFactors_mul (by omega : m ≠ 0) hp.ne_zero] at hs
  rcases Finset.mem_union.mp hs with hs|hs
  · exact h.before r (List.mem_cons_of_mem _ hr) _ hs
  · rw [(Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hs) hp).mp
      (Nat.dvd_of_mem_primeFactors hs)]
    exact ho r hr

theorem Last.step (h : Last m X (p::l)) :
    a (m*p) = (a m*X+p)*10+1 := by
  rw [append_prime h.cofactor (h.primes p List.mem_cons_self)
    (h.before p List.mem_cons_self),h.width p List.mem_cons_self]

private theorem Last.range (h : Last m X l) :
    a m*(10*X)^l.length ≤ a (m*l.prod) ∧
    a (m*l.prod) < (a m+1)*(10*X)^l.length := by
  induction l generalizing m with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hl,hu⟩ := ih h.tail
    have hp := lt_shift p
    rw [h.width p List.mem_cons_self] at hp
    rw [List.prod_cons,← mul_assoc,List.length_cons,pow_succ',
      ← mul_assoc,← mul_assoc (a m+1)]
    rw [h.step] at hl hu
    exact ⟨le_trans (Nat.mul_le_mul_right _ (by nlinarith)) hl,
      lt_of_lt_of_le hu (Nat.mul_le_mul_right _ (by nlinarith))⟩

theorem Last.normal (h : Last m X (p::q::l)) :
    ∃ g : ℝ, 1 ≤ g ∧ g ≤ 3 ∧
      (a (m*(p::q::l).prod):ℝ)/(10*X:ℝ)^(p::q::l).length =
        a m+(p:ℝ)/X+(1+(q:ℝ)/X)*(1/(10*X:ℝ))+g*(1/(10*X:ℝ))^2 := by
  have hx : 0 < X := (h.width p List.mem_cons_self) ▸ shift_pos p
  have hb : (a (m*p*q):ℝ) ≤ a (m*p*q*l.prod)/(10*X:ℝ)^l.length ∧
      (a (m*p*q*l.prod):ℝ)/(10*X:ℝ)^l.length < a (m*p*q)+1 := by
    rw [le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    exact_mod_cast h.tail.tail.range
  let g := 1+((a (m*p*q*l.prod):ℝ)/(10*X:ℝ)^l.length - a (m*p*q))
  refine ⟨g,by unfold g; linarith,by unfold g;linarith,?_⟩
  unfold g
  rw [List.prod_cons,List.prod_cons,← mul_assoc,← mul_assoc,h.tail.step,h.step]
  simp only [List.length_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,pow_succ]
  field_simp
  ring

end DecimalFixedPoint.Balance
