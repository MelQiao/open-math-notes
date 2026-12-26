import TinyPrime

/-! # Precise equivalence to primality in 25 progressions -/

namespace DecimalFixedPoint.Tiny

open OeisA67599 Progression

def Row.term (x : Row) (i : ℕ) := (10*x.A*10^(x.d+x.h*i)+1)/(x.m-10)

theorem statistics : rows.length = 25 ∧ (rows.map Row.m).Nodup ∧
    rows.all (fun x => decide (136 ≤ x.d ∧ x.m < 10^6)) = true := by decide +kernel

theorem classified (m q : ℕ) :
    (2 ≤ m ∧ m-10 < 10^6 ∧ Nat.Prime q ∧ (∀ p ∈ m.primeFactors, p < q) ∧ a (m*q) = m*q) ↔
      ∃ x ∈ rows, x.m = m ∧ ∃ i, x.term i = q ∧ (x.term i).Prime := by
  constructor
  · rintro ⟨hm,hb,hq,hmax,ha⟩
    have eq := (last_prime_iff hm hq hmax).mp ha
    obtain ⟨hl,hu⟩ := prefix_range hq eq
    let d := (Nat.digits 10 q).length
    have hd : 0 < d := (Nat.lt_digits_length_iff (b:=10) (by decide) q).mpr hq.pos
    have hf : fits m d := ⟨q,eq.symm⟩
    obtain ⟨x,hx,rfl⟩ := lookup hm (by omega) (by omega) hf hb
    obtain ⟨i,hi⟩ := index hx hd hf
    obtain ⟨_,_,hA,_⟩ := exact_row hx
    have ht : x.term i = q := by
      rw [Row.term,←hi,←hA]
      exact Nat.div_eq_of_eq_mul_right (by omega) eq.symm
    exact ⟨x,hx,rfl,i,ht,ht.symm ▸ hq⟩
  rintro ⟨x,hx,rfl,i,rfl,hq⟩
  obtain ⟨hm,hb,hA,hl,hu,hd,h₁,hper,he⟩ := exact_row hx
  have hf := (he (x.d+x.h*i)).mpr (by
    rw [Nat.modEq_iff_dvd' (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _)
  rw [←hA] at hl hu
  have ht : term x.m (x.d+x.h*i) = x.term i := by rw [term,Row.term,hA]
  have hw := digits hf (by omega) (by omega) (by omega)
  rw [ht] at hw
  have h₀ := of_decide_eq_true (List.all_eq_true.mp statistics.2.2 x hx)
  have hbig : 10^6 ≤ x.term i :=
    (Nat.lt_digits_length_iff (b:=10) (by decide) _).mp (by omega)
  have hgt := h₀.2
  have hmax : ∀ p ∈ x.m.primeFactors, p < x.term i := fun p hp =>
    ((Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans_lt hgt).trans_le hbig
  refine ⟨hm,hb,hq,hmax,(last_prime_iff hm hq hmax).mpr ?_⟩
  rw [shift,hw]
  rw [←ht,term]
  exact Nat.mul_div_cancel' hf

end DecimalFixedPoint.Tiny

