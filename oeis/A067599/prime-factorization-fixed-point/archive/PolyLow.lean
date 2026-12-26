import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Low coefficients of a polynomial quotient with a prescribed constant remainder -/

namespace DecimalFixedPoint.PolyTail

noncomputable section

open Polynomial

def factors (l : List ℝ) : ℝ[X] := (l.map fun r => X + C r).prod

@[simp] theorem factors_nil : factors [] = 1 := rfl

@[simp] theorem factors_cons (r : ℝ) (l : List ℝ) :
    factors (r::l) = (X+C r)*factors l := rfl

theorem factors_append (l t : List ℝ) :
    factors (l ++ t) = factors l * factors t := by
  simp [factors]

theorem factors_zero (l : List ℝ) : (factors l).coeff 0 = l.prod := by
  induction l with
  | nil => simp
  | cons r l ih => simp [ih]

def den (l : List ℝ) (g : ℝ) := factors l - C g

def alt (Q : ℝ[X]) (j : ℕ) := (-1:ℝ)^j * Q.coeff j

variable {Q T : ℝ[X]} {j D : ℕ} {l : List ℝ} {g a c : ℝ}

private theorem next (r : ℝ) (l : List ℝ) (Q : ℝ[X]) (j : ℕ) :
    alt (factors (r::l)*Q) (j+1) =
        r * alt (factors l*Q) (j+1) - alt (factors l*Q) j := by
  rw [factors_cons,mul_assoc,add_mul]
  simp only [alt,coeff_add,coeff_X_mul,coeff_C_mul,pow_succ]
  ring

/-- Positivity for the current coefficient with any number of initial
linear factors dropped. -/
private def Along (Q : ℝ[X]) (j : ℕ) : List ℝ → Prop
  | [] => 0 < alt Q j
  | r::l => 0 < alt (factors (r::l)*Q) j ∧ Along Q j l

private theorem Along.front (h : Along Q j l) : 0 < alt (factors l*Q) j := by
  cases l with
  | nil => simpa only [Along,factors_nil,one_mul] using h
  | cons _ _ => exact h.1

private theorem Along.back (h : Along Q j l) : 0 < alt Q j := by
  induction l with
  | nil => exact h
  | cons _ _ ih => exact ih h.2

private theorem initial (h : ∀ r ∈ l, 0 < r) (hq : 0 < Q.coeff 0) : Along Q 0 l := by
  induction l with
  | nil => simpa [Along,alt] using hq
  | cons r l ih =>
    refine ⟨?_,ih (fun s hs => h s (List.mem_cons_of_mem _ hs))⟩
    have hp := List.prod_pos h
    simpa only [alt,pow_zero,one_mul,mul_coeff_zero,factors_zero] using mul_pos hp hq

private theorem Along.less (h : Along Q j l) (hh : ∀ r ∈ l, 0 < r) :
    alt (factors l*Q) (j+1) ≤ l.prod * alt Q (j+1) ∧
      (l ≠ [] → alt (factors l*Q) (j+1) < l.prod * alt Q (j+1)) := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have he := (ih h.2 (fun s hs => hh s (List.mem_cons_of_mem _ hs))).1
    have ht := mul_le_mul_of_nonneg_left he (hh r List.mem_cons_self).le
    rw [next,List.prod_cons,mul_assoc]
    have h₁ := lt_of_lt_of_le (sub_lt_self _ h.2.front) ht
    exact ⟨h₁.le,fun _ => h₁⟩

private theorem Along.rise (h : Along Q j l) (hh : ∀ r ∈ l, 0 < r)
    (ht : 0 < alt (factors l*Q) (j+1)) : Along Q (j+1) l := by
  induction l with
  | nil => simpa only [Along,factors_nil,one_mul] using ht
  | cons r l ih =>
    refine ⟨ht,ih h.2 (fun s hs => hh s (List.mem_cons_of_mem _ hs)) ?_⟩
    rw [next] at ht
    have hp := lt_trans h.2.front (sub_pos.mp ht)
    exact pos_of_mul_pos_right hp (hh r List.mem_cons_self).le

def Identity (l : List ℝ) (g a c : ℝ) (D : ℕ) (T Q : ℝ[X]) : Prop :=
  den l g * Q = C a + X^D*(C c*T)

private theorem along (h : Identity l g a c D T Q) (hl : l ≠ []) (hh : ∀ r ∈ l, 0 < r)
    (hg : 0 < g) (hc : g < l.prod) (ha : 0 < a) (hj : j < D) : Along Q j l := by
  induction j with
  | zero =>
    have he := congrArg (fun p : ℝ[X] => p.coeff 0) h
    simp only [den,mul_coeff_zero,coeff_sub,factors_zero,coeff_C_zero,coeff_add,
      coeff_X_pow,if_neg (show 0 ≠ D by omega),zero_mul,add_zero] at he
    apply initial hh
    exact pos_of_mul_pos_right (ha.trans_eq he.symm) (by linarith)
  | succ j ih =>
    have hi := ih (by omega)
    have he := congrArg (fun p : ℝ[X] => p.coeff (j+1)) h
    simp only [den,sub_mul,coeff_sub,coeff_C_mul,coeff_add,coeff_C,
      if_neg (show j+1 ≠ 0 by omega),coeff_X_pow_mul',if_neg hj.not_ge,zero_add] at he
    have he' : alt (factors l*Q) (j+1) = g * alt Q (j+1) := by
      unfold alt
      rw [sub_eq_zero.mp he]
      ring
    have hs := (hi.less hh).2 hl
    rw [he'] at hs
    have hq : 0 < alt Q (j+1) :=
      pos_of_mul_pos_right (by rw [sub_mul];exact sub_pos.mpr hs) (sub_nonneg.mpr hc.le)
    exact hi.rise hh (he'.symm ▸ mul_pos hg hq)

theorem low (h : Identity l g a c D T Q) (hl : l ≠ []) (hh : ∀ r ∈ l, 0 < r)
    (hg : 0 < g) (hc : g < l.prod) (ha : 0 < a) (hj : j < D) : 0 < alt Q j :=
  (along h hl hh hg hc ha hj).back

private theorem final_factor (t : List ℝ) (r : ℝ)
    (h : Along Q j (t++[r])) : 0 < alt (factors [r]*Q) j := by
  induction t with
  | nil => exact h.front
  | cons _ _ ih => exact ih h.2

theorem low_slope (h : Identity l g a c D T Q) (hh : ∀ r ∈ l, 0 < r)
    (hg : 0 < g) (hc : g < l.prod) (ha : 0 < a)
    (hj : j+1 < D) {r : ℝ} (hr : r ∈ l) : alt Q j < r * alt Q (j+1) := by
  obtain ⟨y,z,hy⟩ := List.append_of_mem hr
  subst l
  have hp : ∀ x ∈ y++r::z, 0 < x := hh
  have hi : Identity (y++z++[r]) g a c D T Q := by
    unfold Identity den at h ⊢
    rw [factors_append,factors_cons] at h
    rw [factors_append,factors_append,factors_cons,factors_nil,mul_one,
      mul_assoc,mul_comm (factors z)]
    exact h
  have hc' : g < (y++z++[r]).prod := by
    rw [List.prod_append,List.prod_cons] at hc
    rw [List.prod_append,List.prod_append,List.prod_cons,List.prod_nil,mul_one,
      mul_assoc,mul_comm z.prod]
    exact hc
  have hh' : ∀ x ∈ y++z++[r], 0 < x := by
    intro x hx
    apply hp
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    tauto
  have hl : y++z++[r] ≠ [] := by simp
  have hv := final_factor (y++z) r (along hi hl hh' hg hc' ha hj)
  rw [next,factors_nil,one_mul] at hv
  exact sub_pos.mp hv

end

end DecimalFixedPoint.PolyTail
