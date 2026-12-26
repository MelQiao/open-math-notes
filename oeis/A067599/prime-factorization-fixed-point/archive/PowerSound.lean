import PowerRead
import PeriodLift

/-! # Correctness of the necessary test on encoded powers -/

namespace DecimalFixedPoint.PowerRead

open OeisA67599 Tail

variable {U n M S limit d : ℕ}

set_option exponentiation.threshold 1001 in
private theorem at_prime (hn : 2≤n) (hn' : n≤10^256) (p : ℕ) (hp : p ∈ n.primeFactors) :
    p<10^257 ∧ 1≤n.factorization p ∧ n.factorization p<1000 := by
  have h := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
  have he := exponent_pos hn hp
  refine ⟨by omega,he,?_⟩
  by_contra! hl
  have ht := Nat.le_of_dvd (by omega : 0<n) (Nat.ordProj_dvd n p)
  change p^(n.factorization p)≤n at ht
  have hp' := (Nat.prime_of_mem_primeFactors hp).two_le
  have hh := (Nat.pow_le_pow_left hp' 1000).trans (Nat.pow_le_pow_right (by omega) hl)
  have : 10^256<2^1000 := by decide +kernel
  omega

private theorem sound (hn : 2≤n) (hn' : n≤10^256) (ht : n.Coprime 10)
    (hu : n≤U) (hw : U<10*n) (hs : n≠S)
    (l : List ℕ) (t : ℕ) (ho : l.Pairwise (· > ·))
    (hl : ∀ p ∈ l, p ∈ n.primeFactors ∧ p<limit)
    (hm : M*value n l.reverse=n) :
    other U S t (code n l.reverse) M limit=true := by
  induction l generalizing M limit t with
  | nil =>
    simp only [List.reverse_nil,value,List.map_nil,List.prod_nil,mul_one] at hm
    subst M
    cases t with
    | zero => rfl
    | succ t =>
      simp only [other,code,List.reverse_nil,List.flatMap_nil,List.foldl_nil,Bool.cond_eq_ite,
        Nat.beq_eq,if_true,Bool.and_eq_true,Nat.ble_eq,Bool.not_eq_true']
      exact ⟨hw,Bool.eq_false_iff.mpr (fun h => hs (Nat.beq_eq.mp h))⟩
  | cons p l ih =>
    have hp := (hl p List.mem_cons_self).1
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hcop := ht.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    have hlim := (hl p List.mem_cons_self).2
    obtain ⟨hs',he,he'⟩ := at_prime hn hn' p hp
    have hv : value n (p :: l).reverse = value n l.reverse * p^(n.factorization p) := by
      simp [value]
    have hc : code n (p :: l).reverse =
        (code n l.reverse * shift p+p)*shift (n.factorization p)+n.factorization p := by
      simp [code,concatenateNats,shift]
    rw [hv,mul_comm (value n l.reverse),←mul_assoc] at hm
    have hv' : M*p^(n.factorization p)≤U :=
      (Nat.le_of_dvd (by omega : 0<n) ⟨_,hm.symm⟩).trans hu
    cases t with
    | zero => rfl
    | succ t =>
      rw [List.pairwise_cons] at ho
      apply read_last hprime hcop hlim hs' hv' he he' hc
      exact ih _ ho.2 (fun r hr => ⟨(hl r (List.mem_cons_of_mem _ hr)).1,ho.1 _ hr⟩) hm

theorem possible (hd : Progression.fits n d) (hl : 10*a n<n-10)
    (hu : n-10≤100*a n) (hn' : n≤10^256) (hs : n ≠ S) : bad S (a n) = true := by
  have hn : 2≤n := by omega
  have ht := ((Nat.coprime_sub_self_right (by omega : 10≤n)).mp (Progression.coprime hd)).symm
  let l := n.primeFactorsList.dedup
  have hv : value n l=n := by
    have h' : l.toFinset=n.primeFactors := by
      ext p
      simp only [l,Nat.primeFactors,List.mem_toFinset,List.mem_dedup]
    unfold value
    rw [←List.prod_toFinset _ (List.nodup_dedup _),h']
    exact (Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)).symm
  have hc : code n l=a n := by
    simp only [code,l,a,if_neg (not_lt.mpr hn),Nat.primeFactorsList_count_eq]
  have ho : l.Pairwise (· < ·) := by
    have h : l.SortedLE := List.sortedLE_iff_pairwise.mpr
      ((Nat.primeFactorsList_sorted n).pairwise.sublist (List.dedup_sublist _))
    exact (h.sortedLT_of_nodup (List.nodup_dedup _)).pairwise
  have hh : ∀ p ∈ l.reverse, p ∈ n.primeFactors ∧ p<100*a n+11 := by
    intro p hp
    have h := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr
      (List.mem_dedup.mp (List.mem_reverse.mp hp))
    have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors h)
    exact ⟨h,by omega⟩
  have he := sound (M:=1) (U:=100*a n+10) hn hn' ht (by omega) (by omega) hs
    l.reverse 128 (List.pairwise_reverse.mpr ho) hh
    (by rw [List.reverse_reverse,hv,one_mul])
  simpa only [List.reverse_reverse,hc,bad] using he

end DecimalFixedPoint.PowerRead
