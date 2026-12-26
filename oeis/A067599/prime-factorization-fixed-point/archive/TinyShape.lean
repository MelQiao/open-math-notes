import Reduction
import TriBounds

/-! # Cofactors with a code of at most five digits -/

namespace DecimalFixedPoint.Tiny

open OeisA67599 Tail Progression

variable {m p r u v d : ℕ}

private theorem shift_low {x : ℕ} (hx : 0 < x) : 10 ≤ shift x :=
  Nat.le_of_dvd (shift_pos _) (shift_dvd hx)

private theorem fold_ge (l : List ℕ) (a : ℕ) : a ≤ l.foldl concatenateNats a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x l ih =>
    exact (Nat.le_mul_of_pos_right _ (shift_pos x)).trans
      ((Nat.le_add_right _ _).trans (ih (concatenateNats a x)))

private theorem long {l : List ℕ} {s : ℕ} (hm : 2 ≤ m)
    (hl : ∀ x ∈ p::r::s::l, x ∈ m.primeFactors) :
    100000 ≤ code m (p::r::s::l) := by
  have hp := hl p (by simp)
  have hr := hl r (by simp)
  have hs := hl s (by simp)
  have step {x a b : ℕ} (h : a ≤ b) (hx : 0 < x) : a*10 ≤ b*shift x+x :=
    (Nat.mul_le_mul h (shift_low hx)).trans (Nat.le_add_right _ _)
  simp only [code,List.flatMap_cons,List.cons_append,List.nil_append,List.foldl_cons]
  apply le_trans _ (fold_ge _ _)
  have h₁ := step (Nat.prime_of_mem_primeFactors hp).pos (exponent_pos hm hp)
  have h₂ := step h₁ (Nat.prime_of_mem_primeFactors hr).pos
  have h₃ := step h₂ (exponent_pos hm hr)
  have h₄ := step h₃ (Nat.prime_of_mem_primeFactors hs).pos
  have h₅ := step h₄ (exponent_pos hm hs)
  simp only [concatenateNats,zero_mul,zero_add]
  exact h₅

private theorem data (hm : 2 ≤ m) :
    let l := m.primeFactorsList.dedup
    l.Pairwise (· < ·) ∧ (∀ p ∈ l, p ∈ m.primeFactors) ∧ code m l = a m ∧ value m l = m := by
  have h : m.primeFactorsList.dedup.SortedLE := List.sortedLE_iff_pairwise.mpr
    ((Nat.primeFactorsList_sorted m).pairwise.sublist (List.dedup_sublist _))
  refine ⟨(h.sortedLT_of_nodup (List.nodup_dedup _)).pairwise,?_,?_,?_⟩
  · exact fun p hp => Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.mem_dedup.mp hp)
  · simp only [a,if_neg (not_lt.mpr hm),Nat.primeFactorsList_count_eq,code]
  have hv : m.primeFactorsList.dedup.toFinset = m.primeFactors := by
    ext p
    rw [List.mem_toFinset,List.mem_dedup,Nat.mem_primeFactors_iff_mem_primeFactorsList]
  unfold value
  rw [←List.prod_toFinset _ (List.nodup_dedup _),hv]
  exact (Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)).symm

theorem shape (hm : 2 ≤ m) (hc : a m < 100000) :
    (∃ p u, p.Prime ∧ 1 ≤ u ∧ m = p^u ∧ a m = p*shift u+u) ∨
    (∃ p u r v, p.Prime ∧ 1 ≤ u ∧ r.Prime ∧ 1 ≤ v ∧ p < r ∧ m = p^u*r^v ∧
      a m = ((p*shift u+u)*shift r+r)*shift v+v) := by
  obtain ⟨ho,hl,ha,hv⟩ := data hm
  generalize m.primeFactorsList.dedup = l at ho hl ha hv
  match l with
  | [] =>
    change 1 = m at hv
    omega
  | [p] =>
    have hp := hl p (by simp)
    simp only [value,List.map_singleton,List.prod_singleton] at hv
    refine .inl ⟨p,_,Nat.prime_of_mem_primeFactors hp,exponent_pos hm hp,hv.symm,?_⟩
    rw [←ha]
    simp [code,concatenateNats,shift]
  | [p,r] =>
    have hp := hl p (by simp)
    have hr := hl r (by simp)
    simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hv
    refine .inr ⟨p,_,r,_,Nat.prime_of_mem_primeFactors hp,exponent_pos hm hp,
      Nat.prime_of_mem_primeFactors hr,exponent_pos hm hr,(List.pairwise_cons.mp ho).1 _ (by simp),
      hv.symm,?_⟩
    rw [←ha]
    simp [code,concatenateNats,shift]
  | _::_::_::_ => exact (hc.not_ge ((long hm hl).trans_eq ha)).elim

end DecimalFixedPoint.Tiny

