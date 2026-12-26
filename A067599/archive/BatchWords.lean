import BatchDigits
import PolyJoin
import Odd

/-! # The two decompositions of a solution at a prime of multiplicity one -/

namespace DecimalFixedPoint.Batch

open OeisA67599 PolyTail DecimalFixedPoint.Odd

variable {m p q R P b : ℕ} {l : List ℕ}

def word : List ℕ → ℕ
  | [] => 0
  | p::s => (p*10+1)*sw s + word s

theorem word_lt (l : List ℕ) : word l < sw l := by
  induction l with
  | nil => simp [sw,word]
  | cons p l ih =>
    have h : p*10+1+1 ≤ shift p*10 := by have := lt_shift p; omega
    rw [word,show sw (p::l) = shift p*10*sw l by simp [sw]]
    exact (show _ < (p*10+1+1)*sw l by nlinarith only [ih]).trans_le
      (Nat.mul_le_mul_right _ h)

theorem append (ho : Ordered m l) :
    a (m*l.prod) = a m*sw l+word l := by
  induction l generalizing m with
  | nil => simp [sw,word]
  | cons p l ih =>
    rw [List.prod_cons,← mul_assoc,ih ho.tail,ho.step,word,
      show sw (p::l) = shift p*10*sw l by simp [sw]]
    ring

theorem alone (ho : Ordered m (p::l)) :
    a (p*l.prod) = word (p::l) := by
  have hp := ho.primes p List.mem_cons_self
  have hpl : Ordered p l := by
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp ho.sorted
    refine ⟨hp.two_le,h₂,fun q hq => ho.primes _ (List.mem_cons_of_mem _ hq),?_⟩
    intro q hq r hr
    have he := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr) hp).mp
      (Nat.dvd_of_mem_primeFactors hr)
    exact he.symm ▸ h₁ q hq
  have he : a p = p*10+1 := by
    simp only [a, if_neg (not_lt.mpr hp.two_le), Nat.primeFactorsList_prime hp,
      show [p].dedup = [p] by simp, List.flatMap_cons, List.flatMap_nil,
      show List.count p [p] = 1 by simp, List.append_nil, List.foldl_cons, List.foldl_nil,
      concatenateNats, zero_mul, zero_add]
    rfl
  rw [append hpl,he,word]

theorem split (ho : Ordered m (p::l)) (he : a (m*p*l.prod) = m*p*l.prod) :
    let R := 10*sw l
    let C := sw l+word l
    C < R ∧ m*p*l.prod = R*(a m*shift p+p)+C ∧
    m*p*l.prod = sw l*a (m*p)+word l ∧
    (p*l.prod)*m = a m*shift p*R+a (p*l.prod) ∧
    (p*l.prod)*m = a m*shift p*R+R*p+C := by
  dsimp only
  have h₁ := word_lt l
  have h₂ := (append ho.tail).symm.trans he
  rw [ho.step] at h₂
  rw [ho.step,alone ho,word]
  refine ⟨by omega,?_,?_,?_,?_⟩
  all_goals nlinarith only [h₂]

#print axioms split

end DecimalFixedPoint.Batch
