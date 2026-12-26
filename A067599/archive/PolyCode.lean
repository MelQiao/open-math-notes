import PolyConflict

/-! # Encoding the variable primes as a polynomial -/

namespace DecimalFixedPoint.PolyTail

noncomputable section

open Polynomial

/-- A block represents the factor u w (X + r) / 10. Here w is the
ratio of its decimal width to that of the first factor. -/
structure Entry where
  u : ℝ
  r : ℝ
  w : ℝ

def Entry.Good (i : Entry) : Prop := 0 < i.u ∧ i.u ≤ 1 ∧ 0 < i.w

def Good (l : List Entry) := ∀ i ∈ l, i.Good

def offsetsOf (l : List Entry) := l.map Entry.r

def bits : List Entry → ℝ[X]
  | [] => 0
  | i::l => C i.u * X^(l.length+1) + C (i.u*i.r+1/i.w)*X^l.length + C (1/i.w)*bits l

def code (A : ℝ) (l : List Entry) := C A * X^l.length + bits l

variable {l : List Entry} {i j : Entry} {A g a c : ℝ} {Q : ℝ[X]} {D : ℕ}

@[simp] theorem offsets_length (l : List Entry) : (offsetsOf l).length = l.length :=
  List.length_map _

@[simp] theorem offsets_cons (i : Entry) (l : List Entry) :
    offsetsOf (i::l) = i.r::offsetsOf l := rfl

theorem Good.head (h : Good (i::l)) : i.Good := h _ List.mem_cons_self

theorem Good.tail (h : Good (i::l)) : Good l := fun s hs => h s (List.mem_cons_of_mem _ hs)

theorem bits_degree (l : List Entry) : (bits l).natDegree ≤ l.length := by
  induction l with
  | nil => simp [bits]
  | cons i l ih =>
    rw [bits,List.length_cons]
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (Nat.le_succ_of_le ih)

theorem code_degree (A : ℝ) (l : List Entry) : (code A l).natDegree ≤ (offsetsOf l).length := by
  rw [offsets_length]
  exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by simp)) (bits_degree l)

theorem bits_eval (i : Entry) (l : List Entry) (x : ℝ) :
    (bits (i::l)).eval x =
      (i.u*(x+i.r)+1/i.w)*x^l.length + (1/i.w)*(bits l).eval x := by
  rw [bits]
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C,pow_succ]
  ring

theorem code_nonneg (h : Good l) (ha : 0 < A) : Nonnegative (offsetsOf l) (code A l) := by
  intro x hx hh
  have hn : 0 ≤ (bits l).eval x := by
    clear ha
    induction l with
    | nil => simp [bits]
    | cons i l ih =>
      have hi := h.head
      have hu := hi.1
      have hw := hi.2.2
      have he := hh i.r List.mem_cons_self
      have ht := ih h.tail (fun s hs => hh s (List.mem_cons_of_mem _ hs))
      rw [bits_eval]
      positivity
  simp only [code,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  positivity

theorem bits_top (h : Good l) : 0 ≤ (bits l).coeff l.length := by
  cases l with
  | nil => simp [bits]
  | cons i l =>
    have h₀ := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (bits_degree l))
    simp only [bits,List.length_cons,coeff_add,coeff_C_mul,coeff_X_pow,if_true,
      if_neg (Nat.succ_ne_self _),h₀,mul_zero,mul_one,add_zero]
    exact h.head.1.le

theorem code_three (h : Good (i::j::l)) (hi : i.w = 1) :
    (reflect (i::j::l).length (code A (i::j::l))).coeff 0 = A+i.u ∧
    (reflect (i::j::l).length (code A (i::j::l))).coeff 1 = 1+i.u*i.r+j.u ∧
    j.u*j.r+1/j.w ≤ (reflect (i::j::l).length (code A (i::j::l))).coeff 2 := by
  have h₀ := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (bits_degree l))
  have h₁ := coeff_eq_zero_of_natDegree_lt (show (bits l).natDegree < l.length+1+1 from
    lt_trans (Nat.lt_succ_of_le (bits_degree l)) (Nat.lt_succ_self _))
  have h₂ := mul_nonneg (show 0 ≤ 1/j.w from one_div_nonneg.mpr h.tail.head.2.2.le)
    (bits_top h.tail.tail)
  rw [rev_small (by simp),rev_small (by simp),rev_small (by simp)]
  simp only [code,bits,List.length_cons,coeff_add,coeff_C_mul,coeff_X_pow,hi,
    Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
  simp [h₀,h₁,show l.length+1+1 ≠ l.length by omega,show l.length ≠ l.length+1+1 by omega]
  rw [one_div] at h₂
  constructor <;> linarith


/-- Even over the reals there is no exact polynomial quotient. -/
theorem no_quotient (h : Good (i::j::l)) (hi : i.w = 1) (hb : 2*j.w+2 ≤ A)
    (hg : 0 < g) (ha : 0 < a) (hc : 0 < c) (hd : 0 < D) :
    ¬ Identity (offsetsOf (i::j::l)) g a c D (code A (i::j::l)) Q := by
  have hw := h.tail.head.2.2
  intro he
  apply impossible he (by simp) (code_degree _ _) hg ha hc hd
    (code_nonneg h (by linarith)) hw
  intro hp
  obtain ⟨h₀,h₁,h₂⟩ := code_three (A := A) h hi
  have hu := h.head.1
  have hu' := h.head.2.1
  have hv := h.tail.head.1
  have hv' := h.tail.head.2.1
  have hr := hp i.r List.mem_cons_self
  have hs := hp j.r (List.mem_cons_of_mem _ List.mem_cons_self)
  have ht : 0 ≤ (offsetsOf l).sum := List.sum_nonneg (by
    intro r hmem
    exact (hp r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))).le)
  refine ⟨min i.r j.r,?_,?_,?_,?_⟩
  · rcases min_choice i.r j.r with he|he <;> simp [he]
  · rw [offsets_length,h₀]
    linarith
  · rw [offsets_length,h₁,offsets_cons,offsets_cons,List.sum_cons,List.sum_cons]
    have hm := mul_le_of_le_one_left hr.le hu'
    linarith [min_le_right i.r j.r]
  · rw [offsets_length]
    have hf := mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_left (mul_pos hv hs).le)
      h₂) hw.le
    rw [mul_one_div_cancel hw.ne'] at hf
    exact hf

#print axioms no_quotient

end

end DecimalFixedPoint.PolyTail

