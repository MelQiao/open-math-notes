import TailWidth

/-! # Counting adjacent pairs from 05 through 94 inside decimal blocks -/

namespace DecimalFixedPoint.Marks

open OeisA67599

def bit (x : ℕ) := if 5 ≤ x%100 ∧ x%100 ≤ 94 then 1 else 0

/-- Read a pair, numbering positions from zero at the units digit. -/
def atPos (x i : ℕ) := bit (x / 10^i)

/-- No virtual leading digit is counted. -/
def count (x : ℕ) :=
  ∑ i ∈ Finset.range ((Nat.digits 10 x).length - 1), atPos x i

def endOne (x : ℕ) := if x%10 = 1 then 1 else 0

theorem right {x y i : ℕ} (h : i+2 ≤ (Nat.digits 10 y).length) :
    atPos (concatenateNats x y) i = atPos y i := by
  have hd : 10^i*100 ∣ shift y := by
    rw [show 100=10^2 by rfl, ← pow_add]
    exact pow_dvd_pow 10 h
  have hmod : concatenateNats x y % (10^i*100) = y % (10^i*100) := by
    change (x * shift y + y) % _ = _
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd x), zero_add, Nat.mod_mod]
  unfold atPos bit
  rw [← Nat.mod_mul_right_div_self, hmod, Nat.mod_mul_right_div_self]

theorem cut (x y i : ℕ) :
    atPos (concatenateNats x y) ((Nat.digits 10 y).length+i) = atPos x i := by
  have hc : concatenateNats x y / shift y = x := by
    change (x*shift y+y) / shift y = x
    rw [add_comm, Nat.add_mul_div_right _ _ (shift_pos y), Nat.div_eq_of_lt (lt_shift y), zero_add]
  unfold shift at hc
  unfold atPos
  rw [pow_add, ← Nat.div_div_eq_div_mul, hc]

private theorem boundary {x y : ℕ} (hy : 0 < y) :
    endOne x ≤ atPos (concatenateNats x y) ((Nat.digits 10 y).length-1) := by
  have h := (Nat.lt_digits_length_iff (b := 10) (k := 0) (by decide) y).mpr hy
  have hc : concatenateNats x y / 10^((Nat.digits 10 y).length-1) / 10 = x := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]
    change (x*shift y+y) / shift y = x
    rw [add_comm, Nat.add_mul_div_right _ _ (shift_pos y), Nat.div_eq_of_lt (lt_shift y), zero_add]
  unfold endOne atPos bit
  conv_lhs => rw [← hc]
  split_ifs <;> omega

theorem append_lower (x y : ℕ) :
    count x + endOne x + (count y + endOne y) ≤
      count (concatenateNats x y) + endOne (concatenateNats x y) := by
  by_cases hx : x = 0
  · simp [hx,concatenateNats,endOne,count]
  by_cases hy : y = 0
  · simp [hy,concatenateNats,endOne,count]
  have h := (Nat.lt_digits_length_iff (b := 10) (k := 0) (by decide) y).mpr (by omega)
  have h' := (Nat.lt_digits_length_iff (b := 10) (k := 0) (by decide) x).mpr (by omega)
  have he : endOne (concatenateNats x y) = endOne y := by
    have hd : 10 ∣ x*shift y := dvd_mul_of_dvd_right (Tail.shift_dvd (by omega)) _
    change endOne (x*shift y+y) = endOne y
    unfold endOne
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod]
  have hr : ∑ i ∈ Finset.range ((Nat.digits 10 y).length-1), atPos (concatenateNats x y) i =
      count y := by
    apply Finset.sum_congr rfl
    intro i hi
    exact right (by have := Finset.mem_range.mp hi;omega)
  rw [he, show count (concatenateNats x y) =
      count y + atPos (concatenateNats x y) ((Nat.digits 10 y).length-1) + count x by
    unfold count
    rw [Progression.join_digits,List.length_append, show
      (Nat.digits 10 y).length + (Nat.digits 10 x).length - 1 =
      (Nat.digits 10 y).length + ((Nat.digits 10 x).length-1) by omega, Finset.sum_range_add]
    simp only [cut]
    congr 1
    have hh := Finset.sum_range_succ (atPos (concatenateNats x y)) ((Nat.digits 10 y).length-1)
    rw [Nat.sub_add_cancel (by omega)] at hh
    rw [hh,hr]
    rfl]
  have hb := boundary (x:=x) (y:=y) (by omega)
  omega


theorem prime_end {p : ℕ} (hp : p.Prime) : p%10 ≠ 0 := by
  intro h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h'|h'
  · omega
  exact (by decide : ¬Nat.Prime 10) (by rwa [h'])

private theorem one_block {p : ℕ} (hp : p.Prime) :
    count p + 2 ≤ count (concatenateNats p 1) + endOne (concatenateNats p 1) := by
  have ht := prime_end hp
  have hb : (Nat.digits 10 (1:ℕ)).length = 1 := by decide
  have he : concatenateNats p 1 = p*10+1 := by unfold concatenateNats;rw [hb]; rfl
  have hx : atPos (concatenateNats p 1) 0 = 1 := by
    unfold atPos bit
    rw [he,pow_zero,Nat.div_one]
    split <;> omega
  have hu : endOne (concatenateNats p 1) = 1 := by rw [he];unfold endOne;split <;> omega
  have hl := (Nat.lt_digits_length_iff (b := 10) (k := 0) (by decide) p).mpr hp.pos
  have hp' : (Nat.digits 10 (concatenateNats p 1)).length-1 =
      (Nat.digits 10 (1:ℕ)).length + ((Nat.digits 10 p).length - 1) := by
    rw [Progression.join_digits,List.length_append,hb]
    omega
  unfold count
  rw [hp', Finset.sum_range_add, hu]
  simp only [cut]
  rw [hb, Finset.sum_range_one,hx]
  omega

private theorem total {n : ℕ} (hn : 2 ≤ n) (l : List ℕ)
    (hl : ∀ p ∈ l, p ∈ n.primeFactors) (x : ℕ) :
    let y := (l.flatMap fun p => [p, n.factorization p]).foldl concatenateNats x
    count x + endOne x + (l.map fun p => if n.factorization p < 2 then count p + 2 else 0).sum
      ≤ count y + endOne y := by
  induction l generalizing x with
  | nil => simp
  | cons p l ih =>
    have hp := hl p (by simp)
    have hh := ih (fun u hu => hl u (List.mem_cons_of_mem p hu))
      (concatenateNats (concatenateNats x p) (n.factorization p))
    have he : concatenateNats (concatenateNats x p) (n.factorization p) =
        concatenateNats x (concatenateNats p (n.factorization p)) := by
      rw [← Nat.digits_inj_iff (b:=10)]
      simp only [Progression.join_digits,List.append_assoc]
    have h := append_lower x (concatenateNats p (n.factorization p))
    have hb : (if n.factorization p < 2 then count p + 2 else 0) ≤
        count (concatenateNats p (n.factorization p)) + endOne (concatenateNats p (n.factorization p)) := by
      split
      · rw [show n.factorization p = 1 by have := exponent_pos hn hp;omega]
        exact one_block (Nat.prime_of_mem_primeFactors hp)
      exact Nat.zero_le _
    dsimp only at hh
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons, List.map_cons, List.sum_cons]
    rw [he] at hh ⊢
    rw [← add_assoc]
    exact (Nat.add_le_add_right (le_trans (Nat.add_le_add_left hb _) h) _).trans hh

/-- One pair within each singleton block and one at the next boundary. -/
theorem inside {n : ℕ} (hn : 2 ≤ n) (ha : a n = n) :
    (∑ p ∈ Length.once n, count p) + 2*few n 2 ≤ count n + 1 := by
  let l := n.primeFactorsList.dedup
  have h : l.toFinset = n.primeFactors := by
    ext p
    rw [List.mem_toFinset,Nat.mem_primeFactors_iff_mem_primeFactorsList,List.mem_dedup]
  have ht := total hn l (fun p hp => h ▸ List.mem_toFinset.mpr hp) 0
  have hc : (l.flatMap fun p => [p,n.factorization p]).foldl concatenateNats 0 = n := by
    simpa only [a,if_neg (not_lt.mpr hn),Nat.primeFactorsList_count_eq,l] using ha
  dsimp only at ht
  rw [hc, ← List.sum_toFinset _ (show l.Nodup from List.nodup_dedup _),h,
    ← Finset.sum_filter, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,mul_comm _ 2] at ht
  have he : endOne n ≤ 1 := by unfold endOne;split <;> omega
  unfold Length.once few
  omega

end DecimalFixedPoint.Marks
