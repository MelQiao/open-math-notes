import TailWidth

/-! # The radical of a possible prefix and its decimal encoding -/

namespace DecimalFixedPoint.Barcode

open OeisA67599

variable {M : ℕ}

private theorem from_block (hm : 2 ≤ M) (l : List ℕ) (hl : ∀ p ∈ l, p ∈ M.primeFactors)
    (h0 : l ≠ []) (x : ℕ) :
    (x+1)*(l.map fun p => 10*p).prod <
      (l.flatMap fun p => [p,M.factorization p]).foldl concatenateNats x := by
  induction l generalizing x with
  | nil => contradiction
  | cons p l ih =>
    have hp := hl p (by simp)
    let y := concatenateNats (concatenateNats x p) (M.factorization p)
    have he := exponent_pos hm hp
    have hd : 10 ≤ shift (M.factorization p) :=
      Nat.le_of_dvd (shift_pos _) (Tail.shift_dvd he)
    have hy : (x+1)*(10*p) < y := by
      have h : (x+1)*p ≤ x*shift p+p := by
        rw [add_mul,one_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (lt_shift p).le) _
      change _ < (x*shift p+p)*shift (M.factorization p) + M.factorization p
      rw [mul_comm 10,← mul_assoc]
      exact (Nat.mul_le_mul h hd).trans_lt (Nat.lt_add_of_pos_right he)
    simp only [List.map_cons,List.prod_cons,List.flatMap_cons,List.cons_append,
      List.nil_append,List.foldl_cons,← mul_assoc]
    rw [← mul_assoc] at hy
    by_cases ht : l = []
    · subst l
      simpa using hy
    apply lt_of_le_of_lt _ (ih (fun u hu => hl u (List.mem_cons_of_mem p hu)) ht y)
    exact Nat.mul_le_mul_right _ (by omega)

theorem word_radical (hm : 2 ≤ M) :
    10^M.primeFactors.card * (∏ p ∈ M.primeFactors, p) < a M := by
  let l := M.primeFactorsList.dedup
  have hl : l.toFinset = M.primeFactors := by
    ext p
    rw [List.mem_toFinset,List.mem_dedup,Nat.mem_primeFactors_iff_mem_primeFactorsList]
  have hn : l ≠ [] := by
    intro h
    have he := Nat.nonempty_primeFactors.mpr hm
    rw [← hl,h] at he
    simp at he
  have h := from_block hm l (fun p hp => hl ▸ List.mem_toFinset.mpr hp) hn 0
  rw [← List.prod_toFinset _ (show l.Nodup from List.nodup_dedup _), hl,
    Finset.prod_mul_distrib,Finset.prod_const] at h
  simpa only [zero_add,one_mul,a,if_neg (not_lt.mpr hm),Nat.primeFactorsList_count_eq,l] using h

/-- If M divides a squarefree number times V, then V alone must supply
the entire excess over the decimal widths of the distinct primes. -/
theorem excess {U V L : ℕ} (hm : 2 ≤ M) (hu : Squarefree U) (hv : 0 < V)
    (hd : M ∣ U*V) (hs : L * a M < M) : L * 10^M.primeFactors.card < V := by
  obtain ⟨a,b,ha,hb,he⟩ := Nat.dvd_mul.mp hd
  have hr := Finset.prod_dvd_prod_of_subset a.primeFactors M.primeFactors id
    (Nat.primeFactors_mono (show a ∣ M from ⟨b,he.symm⟩) (by omega))
  simp only [id_eq,Nat.prod_primeFactors_of_squarefree (hu.squarefree_of_dvd ha)] at hr
  let R := ∏ p ∈ M.primeFactors, p
  have hp : 0 < R := Finset.prod_pos (fun p h => (Nat.prime_of_mem_primeFactors h).pos)
  have hh : M ≤ R * V := Nat.le_of_dvd (Nat.mul_pos hp hv) (he ▸ Nat.mul_dvd_mul hr hb)
  apply Nat.lt_of_mul_lt_mul_right
  rw [mul_assoc,mul_comm V R]
  exact ((Nat.mul_le_mul_left L (word_radical hm).le).trans_lt hs).trans_le hh

end DecimalFixedPoint.Barcode
