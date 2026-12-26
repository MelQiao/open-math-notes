import ShortSlots

/-! # An extra factor 100 in the bound for a proper prefix -/

namespace DecimalFixedPoint.ShortPeriod
open OeisA67599 Triples

variable {n p q b W v r : ℕ}

private theorem block (hn : 2 ≤ n) (hp : p ∈ n.primeFactors) (hl : 100 ≤ p) :
    width n p ≤ p^(n.factorization p)*(if n.factorization p=1 then 100 else 1) := by
  have hv := exponent_pos hn hp
  have ht := shift_le (by omega : 0 < p)
  unfold width
  split
  · rename_i he
    rw [he,shift_digit (by decide : 0 < 1) (by decide),pow_one]
    omega
  rw [mul_one]
  have he : 2 ≤ n.factorization p := by omega
  calc
    _ ≤ (10*p)*(10*p^(n.factorization p-2)) :=
       Nat.mul_le_mul ht (Weight.exp_cover (.inl rfl) (by omega) he)
    _ = (100*p)*p^(n.factorization p-2) := by ring
    _ ≤ (p*p)*p^(n.factorization p-2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl)
    _ = _ := by rw [← pow_two,← pow_add,Nat.add_sub_of_le he]

theorem large_primes (hn : 2 ≤ n) (ha : n ≤ 100*a n+11) (hq : q ∈ n.primeFactors)
    (hl : ∀ p ∈ n.primeFactors, 100 ≤ p) :
    q^(n.factorization q) < 100*width n q*100^(singles n).card := by
  let f (p : ℕ) := p^(n.factorization p)
  let s := n.primeFactors.erase q
  have ht : (∏ p ∈ s, width n p) ≤ (∏ p ∈ s, f p)*100^(singles n).card := by
    have h := Finset.prod_le_prod' (s:=s) (fun p hp =>
      block hn (Finset.mem_of_mem_erase hp) (hl p (Finset.mem_of_mem_erase hp)))
    rw [Finset.prod_mul_distrib,← Finset.prod_filter,Finset.prod_const] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _)))))
  have hp : 0 < ∏ p ∈ s, f p := Finset.prod_pos fun p h =>
    Nat.pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h)).pos
  have h : (∏ p ∈ n.primeFactors, f p) < 100*∏ p ∈ n.primeFactors, width n p := by
    have h₁ := blocks_lt n n.primeFactorsList.dedup 0
    simp only [a, if_neg (not_lt.mpr hn), Nat.primeFactorsList_count_eq] at ha
    rw [zero_add, one_mul, ← List.prod_toFinset _ (List.nodup_dedup _)] at h₁
    have h₂ : n.primeFactorsList.dedup.toFinset = n.primeFactors := by
      ext p
      simp only [Nat.primeFactors, List.mem_toFinset, List.mem_dedup]
    rw [h₂] at h₁
    unfold f
    rw [← Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)]
    change n < 100*n.primeFactors.prod (width n)
    omega
  rw [← Finset.mul_prod_erase _ f hq,← Finset.mul_prod_erase _ (width n) hq] at h
  apply (Nat.mul_lt_mul_right hp).mp
  refine h.trans_le ((Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left _ ht)).trans ?_)
  exact le_of_eq (by ac_rfl)

private theorem exponent_width (hv : 5 ≤ v) : 10000*shift v ≤ 10^v := by
  by_cases h : v < 10
  · rw [shift_digit (by omega) h]
    exact Nat.pow_le_pow_right (by decide : 0 < 10) hv
  have hg (x : ℕ) (hx : 10 ≤ x) : x ≤ 10^(x-5) := by
    induction x,hx using Nat.le_induction with
    | base => decide
    | succ x hx ih =>
      rw [show x+1-5=x-5+1 by omega,pow_succ]
      omega
  have ht := Nat.mul_le_mul_left 10000 ((shift_le (by omega : 0 < v)).trans
    (Nat.mul_le_mul_left 10 (hg v (by omega))))
  exact ht.trans (by
    rw [← mul_assoc,show 10000*10=10^5 by decide,← pow_add,Nat.add_sub_of_le hv])

theorem last_budget (hq : 100 ≤ q) (hv : 5 ≤ v) (hr : 2*r < v) :
    100*(shift q*shift v)*100^(((Nat.digits 10 q).length-2)*r) ≤ q^v := by
  let k := (Nat.digits 10 q).length
  have hk : 2 ≤ k := (Nat.lt_digits_length_iff (b:=10) (k:=1) (by decide) q).mpr
    (show 10^1 ≤ q by omega)
  have hs : shift q=100*10^(k-2) := by
    rw [show 100=10^2 by decide,← pow_add,Nat.add_sub_of_le hk]
    rfl
  have hu := shift_le (by omega : 0 < q)
  rw [hs] at hu
  have hx : 10*10^(k-2) ≤ q := by omega
  have ht : 10^(k-2)*100^((k-2)*r) ≤ (10^(k-2))^v := by
    rw [show 100=10^2 by decide,← pow_mul,← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith only [Nat.mul_le_mul_left (k-2) hr]
  rw [hs]
  calc
    _ = (10000*shift v)*(10^(k-2)*100^((k-2)*r)) := by unfold k;ring
    _ ≤ 10^v*(10^(k-2))^v := Nat.mul_le_mul (exponent_width hv) ht
    _ ≤ q^v := by rw [← mul_pow];exact Nat.pow_le_pow_left hx _

private theorem zero_budget (hq : 100 ≤ q) (hv : 3 ≤ v) :
    100*(shift q*shift v) ≤ q^v := by
  by_cases hz : 5 ≤ v
  · simpa using last_budget hq hz (show 2*0 < v by omega)
  have hs : shift v=10 := shift_digit (by omega) (by omega)
  have hu := shift_le (by omega : 0 < q)
  have ht := Nat.pow_le_pow_right (by omega : 0 < q) hv
  have hx := Nat.mul_le_mul_right q (Nat.pow_le_pow_left hq 2)
  rw [← pow_succ,show 2+1=3 by rfl] at hx
  rw [hs]
  omega

theorem Data.impossible {h V w k t : ℕ} (H : Data n h V w k t) : False := by
  obtain ⟨z,hz,hmax,hv,hc⟩ := H.last
  have h₁ := large_primes H.hm H.top hz H.all_large
  have h₂ := Nat.mul_le_mul_left (100*width n z)
    (Nat.pow_le_pow_right (by decide : 0 < 100) (H.capacity hmax))
  have h₃ := h₁.trans_le h₂
  rcases hc with hc|⟨hu,hv'⟩
  · rw [hc,mul_zero,pow_zero,mul_one] at h₃
    exact h₃.not_ge (zero_budget (H.all_large _ hz) hv)
  exact h₃.not_ge (last_budget (H.all_large _ hz) hu hv')

end DecimalFixedPoint.ShortPeriod
