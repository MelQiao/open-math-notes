import SmoothWalk

/-! # From the ordered prime factors in A067599 to the two-sided search -/

namespace DecimalFixedPoint.Smooth

open OeisA67599 Tail DecimalFixedPoint.Odd

private theorem code_cons (n p : ℕ) (l : List ℕ) :
    code n (p::l) = (p*shift (n.factorization p)+n.factorization p)*space n l + code n l := by
  have hf (a : ℕ) : fill n l a = a*space n l+code n l := by
    induction l generalizing a with
    | nil => simp [space,fill,code]
    | cons q l ih =>
      have hb (b : ℕ) : fill n (q::l) b =
          fill n l ((b*shift q+q)*shift (n.factorization q)+n.factorization q) := by
        simp [fill,concatenateNats,shift]
      change fill n (q :: l) a = a * (width n q * space n l) + fill n (q::l) 0
      rw [hb,hb,ih,ih,width]
      ring
  change fill n (p::l) 0 = _
  rw [show fill n (p::l) 0 = fill n l (p*shift (n.factorization p)+n.factorization p) by
    simp [fill,concatenateNats,shift]]
  exact hf _

private theorem actual {n : ℕ} {gs : List Entry} {l : List ℕ} (hg : Proper gs)
    (hs : l.Sublist (gs.map Entry.p))
    (he : ∀ p ∈ l, 1 ≤ n.factorization p ∧ n.factorization p ≤ 131) :
    Chain gs ⟨value n l,code n l,space n l⟩ := by
  induction gs generalizing l with
  | nil =>
    simp only [List.map_nil,List.sublist_nil] at hs
    subst l
    exact .nil
  | cons t gs ih =>
    rw [List.map_cons] at hs
    cases hs with
    | cons _ hs => exact .skip (ih (proper_rest hg) hs he)
    | cons_cons _ hs =>
      obtain ⟨hp,hh⟩ := he t.p (List.mem_cons_self ..)
      obtain ⟨hq,hu⟩ := proper_head hg
      have h := Chain.take (g := t) hp hh (ih (proper_rest hg) hs
        (fun p h => he p (List.mem_cons_of_mem _ h)))
      simpa only [join,stamp,rawPow,Nat.mul_eq,Nat.add_eq,widthOf_eq hq.pos hu,radix_eq hp hh,
        value,code_cons,space,List.map_cons,List.prod_cons,width] using h

private theorem primes : ∀ p : Fin 53, (p.val).Prime → p.val ∈ table.map Entry.p := by
  decide +kernel

private theorem sorted : (table.map Entry.p).Pairwise (· < ·) := by
  decide +kernel

theorem large_factor {n : ℕ} (hn : 2 ≤ n) (ha : a n = n)
    (h : search.accept = true) : ∃ p ∈ n.primeFactors, 53 ≤ p := by
  by_contra! hm
  have hsub : n.primeFactors ⊆ (table.map Entry.p).toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (primes ⟨p,hm p hp⟩ (Nat.prime_of_mem_primeFactors hp))
  have hf : few n 2 ≤ 15 := by
    have hs : (table.map Entry.p).toFinset.card = 15 := by decide +kernel
    exact (Finset.card_filter_le _ _).trans ((Finset.card_le_card hsub).trans hs.le)
  have hexp (p : ℕ) (hp : p ∈ n.primeFactors) :
      1 ≤ n.factorization p ∧ n.factorization p ≤ 131 := by
    refine ⟨exponent_pos hn hp,?_⟩
    by_cases he : 2 ≤ n.factorization p
    · have := (repeated_bound hn ha hp he).2
      omega
    · omega
  obtain ⟨ho,hl,hc,hv,_⟩ := Counting.factor_data hn ha ((Nat.lt_two_pow_self (n := n)).trans_le
    (Nat.pow_le_pow_left (by decide : 2 ≤ 10) _))
  have hs := Cube.ordered_sublist ho sorted
    (fun p hp => List.mem_toFinset.mp (hsub (hl p hp)))
  have ht := actual proper_table hs (fun p hp => hexp p (hl p hp))
  exact exclude ht (hv.trans hc.symm) h

end DecimalFixedPoint.Smooth
