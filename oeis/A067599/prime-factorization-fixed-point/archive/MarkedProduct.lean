import MarkedResidue

/-! # A nonzero multiple of a decimal place value from a fixed point -/

namespace DecimalFixedPoint.Marks

open OeisA67599 Length

variable {n q : ℕ}

theorem factor_once (hn : 2 ≤ n) : n = repeatedPart n * ∏ p ∈ once n, p := by
  have he := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
  rw [← separate] at he
  refine he.trans ?_
  apply congrArg (repeatedPart n * ·)
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
  rw [show n.factorization p = 1 by have := exponent_pos hn hp;omega,pow_one]

theorem large_part (hn : 2 ≤ n) (ha : a n = n) (hq : q ∈ once n) :
    11 < repeatedPart n := by
  have hw := Progression.word_width hn
  rw [ha,← separate] at hw
  have hpos (p : ℕ) (hp : p ∈ once n) : 0 < p :=
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hlt : (∏ p ∈ once n, 10*p) < ∏ p ∈ once n, width n p := by
    apply Finset.prod_lt_prod_of_nonempty _ _ ⟨q,hq⟩
    · exact fun p hp => Nat.mul_pos (by decide) (hpos p hp)
    intro p hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    rw [width,show n.factorization p = 1 by have := exponent_pos hn hp;omega,
      shift_digit (by decide : 0 < 1) (by decide), mul_comm (shift p)]
    exact Nat.mul_lt_mul_of_pos_left (lt_shift _) (by decide)
  rw [Finset.prod_mul_distrib,Finset.prod_const] at hlt
  have h10 : 10 ≤ 10^(once n).card := le_self_pow₀ (by decide)
    (Finset.card_pos.mpr ⟨q,hq⟩).ne'
  have hm : (∏ p ∈ many n, width n p) < repeatedPart n := by
    have hi := lt_of_le_of_lt (Nat.mul_le_mul_right _ h10) hlt
    have hh := (Nat.mul_lt_mul_of_pos_left hi
      (Finset.prod_pos (fun p _ => width_pos n p))).trans_le
      (hw.symm.le.trans (shift_le (by omega)))
    conv_rhs at hh => rw [factor_once hn]
    rw [← mul_assoc,← mul_assoc 10,mul_comm _ 10] at hh
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right hh)
  obtain ⟨p,hp⟩ : (many n).Nonempty := by
    by_contra hh
    have ht := Finset.not_nonempty_iff_eq_empty.mp hh
    change (∏ p ∈ many n, width n p) < ∏ p ∈ many n, p^n.factorization p at hm
    simp [ht] at hm
  have he := exponent_pos hn (Finset.mem_filter.mp hp).1
  have hp' := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hg := Nat.mul_le_mul
    (Nat.le_of_dvd (shift_pos _) (Tail.shift_dvd hp'))
    (Nat.le_of_dvd (shift_pos _) (Tail.shift_dvd he))
  have hlo := Nat.le_of_dvd (Finset.prod_pos (s:=many n) (fun p _ => width_pos n p))
    (Finset.dvd_prod_of_mem (width n) hp)
  exact lt_trans (lt_of_lt_of_le (by decide : 11 < 10*10) (hg.trans hlo)) hm

private theorem product_congr (S : Finset ℕ) (i : ℕ) :
    (∏ p ∈ S, trunc p i) ≡ ((∏ p ∈ S, p : ℕ) : ℤ) [ZMOD (10:ℤ)^(i+1)] := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S h ih =>
    rw [Finset.prod_insert h,Finset.prod_insert h,Nat.cast_mul]
    exact (trunc_congr a i).mul ih

private theorem product_abs (S : Finset ℕ) (i : ℕ) :
    (∏ p ∈ S, trunc p i).natAbs = ∏ p ∈ S, (trunc p i).natAbs := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S h ih => rw [Finset.prod_insert h,Finset.prod_insert h,Int.natAbs_mul,ih]

/-- Each truncation gives a lower bound on the product of the signed residues. -/
theorem product_lower (hn : 2 ≤ n) (ha : a n = n) (hq : q ∈ once n) (i : ℕ)
    (he : (n:ℤ) ≡ 10*(q:ℤ)+1 [ZMOD (10:ℤ)^(i+1)]) :
    10^(i+1) ≤ (repeatedPart n+11) * ∏ p ∈ once n, (trunc p i).natAbs := by
  let V := (repeatedPart n : ℤ)*(∏ p ∈ once n, trunc p i)
  let W := 10*trunc q i + 1
  have hV : V ≡ (n:ℤ) [ZMOD (10:ℤ)^(i+1)] := by
    conv_rhs => rw [factor_once hn,Nat.cast_mul]
    exact (Int.ModEq.refl _).mul (product_congr _ _)
  have hW : W ≡ 10*(q:ℤ)+1 [ZMOD (10:ℤ)^(i+1)] :=
    ((Int.ModEq.refl _).mul (trunc_congr q i)).add (Int.ModEq.refl _)
  let P := ∏ p ∈ once n, (trunc p i).natAbs
  have hP : 0 < P := Finset.prod_pos (fun p hp =>
    (trunc_bounds (prime_end (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)) i).1)
  have hv : V.natAbs = repeatedPart n * P := by
    unfold V
    rw [Int.natAbs_mul,product_abs]
    rfl
  have hw : W.natAbs ≤ 11*P := by
    have ht : (trunc q i).natAbs ≤ P :=
      Nat.le_of_dvd hP (Finset.dvd_prod_of_mem (fun p => (trunc p i).natAbs) hq)
    have hh := Int.natAbs_add_le (10*trunc q i) 1
    rw [Int.natAbs_mul,show (10:ℤ).natAbs = 10 by rfl,show (1:ℤ).natAbs = 1 by rfl] at hh
    unfold W
    omega
  have hne : V ≠ W := by
    have hh := Nat.mul_lt_mul_of_pos_right (large_part hn ha hq) hP
    intro h
    rw [h] at hv
    omega
  have hd := Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp (hW.trans (hV.trans he).symm))
  rw [Int.natAbs_pow] at hd
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) hd
  apply hh.trans
  rw [add_mul]
  exact (Int.natAbs_sub_le V W).trans (Nat.add_le_add hv.le hw)

end DecimalFixedPoint.Marks
