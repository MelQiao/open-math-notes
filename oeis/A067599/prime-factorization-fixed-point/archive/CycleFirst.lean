import CycleRead

/-! # Locating the smallest prime in a three-digit period -/

namespace DecimalFixedPoint.Triples
open OeisA67599 Tiles

variable {n W b p v x z s : ℕ}

theorem pair_position (hn : 2 ≤ n) (hp : p ∈ n.primeFactors) (hv : n.factorization p=1) :
    ∃ M x S, S<10^x ∧ a n=(M*shift (10*p+1)+(10*p+1))*10^x+S := by
  obtain ⟨l,r,he⟩ := List.append_of_mem (List.mem_dedup.mpr
    (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp))
  let u := (l.flatMap fun q => [q,n.primeFactorsList.count q]).foldl concatenateNats 0
  have hp' := (Nat.prime_of_mem_primeFactors hp).pos
  let i := (Nat.digits 10 p).length
  have hg : 10^i≤10*p+1 := by
    have h := shift_le hp'
    unfold shift at h
    exact h.trans (by omega)
  have ht : shift (10*p+1)=shift p*10 := by
    have hx := (Nat.lt_digits_length_iff (b:=10) (k:=i) (by decide) (10*p+1)).mpr hg
    have hz := (Nat.digits_length_le_iff (b:=10) (k:=i+1) (by decide) (10*p+1)).mpr
      (by
        rw [pow_succ]
        have : p<10^i := lt_shift p
        omega)
    rw [shift,show (Nat.digits 10 (10*p+1)).length=i+1 by omega,pow_succ]
    rfl
  refine ⟨u,?_⟩
  simp only [a,if_neg (not_lt.mpr hn),he]
  rw [List.flatMap_append,List.foldl_append,
    List.flatMap_cons,List.foldl_append,List.foldl_cons,List.foldl_cons,List.foldl_nil,
    Nat.primeFactorsList_count_eq,hv]
  change ∃ x S, S<10^x ∧ List.foldl _ (concatenateNats (concatenateNats u p) 1) _=_
  have hu : concatenateNats (concatenateNats u p) 1=u*shift (10*p+1)+(10*p+1) := by
    change (u*shift p+p)*shift 1+1=_
    rw [ht,shift_digit (by decide : 0<1) (by decide)]
    ring
  rw [hu]
  exact Progression.suffix_digits _ _

theorem Pattern.head (h : Pattern n W b) :
    ∃ p ∈ n.primeFactors, (∀ q ∈ n.primeFactors, p≤q) ∧ p≤W ∧
      ∃ x S, S<10^x ∧ n=(p*shift (n.factorization p)+n.factorization p)*10^x+S := by
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by have := h.hw;omega : W≠1)
  have hq' : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq,hd.trans (by rw [h.he];exact dvd_mul_right _ _),by have := h.hn;omega⟩
  have h₀ (z : ℕ) : z ∈ n.primeFactorsList.dedup ↔ z ∈ n.primeFactors :=
    List.mem_dedup.trans Nat.mem_primeFactors_iff_mem_primeFactorsList.symm
  have ht := (Nat.primeFactorsList_sorted n).pairwise.sublist
    (List.dedup_sublist n.primeFactorsList)
  cases he : n.primeFactorsList.dedup with
  | nil =>
    have hx := (h₀ _).mpr hq'
    simp [he] at hx
  | cons p l =>
    rw [he,List.pairwise_cons] at ht
    have hh (z : ℕ) (hz : z ∈ n.primeFactors) : p≤z := by
      have := (h₀ _).mpr hz
      rw [he,List.mem_cons] at this
      rcases this with rfl|hi
      · exact le_rfl
      exact ht.1 _ hi
    refine ⟨p,(h₀ _).mp (by rw [he];exact List.mem_cons_self),hh,
      (hh _ hq').trans (Nat.le_of_dvd (by have := h.hw;omega) hd),?_⟩
    have ha := h.ha
    simp only [a,if_neg (not_lt.mpr h.hn),he] at ha
    rw [List.flatMap_cons,List.foldl_append,
      List.foldl_cons,List.foldl_cons,List.foldl_nil,Nat.primeFactorsList_count_eq] at ha
    obtain ⟨x,S,hS,hx⟩ := Progression.suffix_digits (l.flatMap fun q => [q,n.primeFactorsList.count q])
      (concatenateNats (concatenateNats 0 p) (n.factorization p))
    rw [ha] at hx
    refine ⟨x,S,hS,?_⟩
    simpa only [concatenateNats,zero_mul,zero_add,shift] using hx

end DecimalFixedPoint.Triples
