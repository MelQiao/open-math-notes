import PolyLow
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-! # A real root to the right of all the linear zeros -/

namespace DecimalFixedPoint.PolyTail

noncomputable section

open Polynomial

variable {Q T : ℝ[X]} {D : ℕ} {l : List ℝ} {g a c : ℝ}

def wall : List ℝ → ℝ
  | [] => 0
  | r::l => max (-r) (wall l)

theorem wall_spec (l : List ℝ) :
    0 ≤ wall l ∧ (∀ r ∈ l, 0 ≤ wall l+r) ∧
      (wall l = 0 ∨ ∃ r ∈ l, wall l+r = 0) := by
  induction l with
  | nil => simp [wall]
  | cons r l ih =>
    rw [wall]
    have ha := le_max_left (-r) (wall l)
    have hb := le_max_right (-r) (wall l)
    refine ⟨ih.1.trans hb,?_,?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with h|h
      · subst s
        linarith
      · linarith [ih.2.1 s h]
    · rcases max_choice (-r) (wall l) with h|h
      · exact Or.inr ⟨r,List.mem_cons_self,by rw [h];ring⟩
      · rw [h]
        rcases ih.2.2 with hh|⟨s,hs,he⟩
        · exact Or.inl hh
        · exact Or.inr ⟨s,List.mem_cons_of_mem r hs,he⟩

theorem factors_eval (l : List ℝ) (x : ℝ) :
    (factors l).eval x = (l.map (fun r => x+r)).prod := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih]

theorem beyond {x : ℝ} (hl : 0 < l.length) (hg : 0 < g)
    (hf : ∀ r ∈ l, g+1 ≤ x+r) : g < (factors l).eval x := by
  induction l with
  | nil => simp at hl
  | cons r l ih =>
    rw [factors_cons,eval_mul,eval_add,eval_X,eval_C]
    have hr := hf r List.mem_cons_self
    have hq : 1 ≤ (factors l).eval x := by
      rw [factors_eval]
      apply List.one_le_prod
      intro y hy
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hy
      linarith [hf s (List.mem_cons_of_mem r hs)]
    exact lt_of_lt_of_le (by linarith : g < x+r) (le_mul_of_one_le_right (by linarith) hq)

def Nonnegative (l : List ℝ) (T : ℝ[X]) : Prop :=
  ∀ x : ℝ, 0 ≤ x → (∀ r ∈ l, 0 ≤ x+r) → 0 ≤ T.eval x

theorem offsets (h : Identity l g a c D T Q) (hl : 0 < l.length)
    (hg : 0 < g) (ha : 0 < a) (hc : 0 < c) (ht : Nonnegative l T) :
    (∀ r ∈ l, 0 < r) ∧ g < l.prod := by
  obtain ⟨hw,hf,hs⟩ := wall_spec l
  have he : g < (factors l).eval (wall l) := by
    by_contra! hh
    have hb : g < (factors l).eval (wall l+g+1) :=
      beyond hl hg (fun r hr => by linarith [hf r hr])
    obtain ⟨x,hx,hxr⟩ := intermediate_value_Icc
      (show wall l ≤ wall l+g+1 by linarith) (factors l).continuousOn
      (show g ∈ Set.Icc ((factors l).eval (wall l))
        ((factors l).eval (wall l+g+1)) from ⟨hh,hb.le⟩)
    have hx₁ := hw.trans hx.1
    have hx₂ := ht x hx₁ (fun r hr => (hf r hr).trans (add_le_add_left hx.1 r))
    have hv := congrArg (fun p : ℝ[X] => p.eval x) h
    simp only [den,eval_mul,eval_C,eval_add,eval_sub,eval_X,eval_pow,hxr,sub_self,zero_mul] at hv
    exact (by positivity : 0 < a+x^D*(c*T.eval x)).ne hv
  rw [factors_eval] at he
  have hn : ∀ r ∈ l, wall l+r ≠ 0 := by
    intro r hr h₀
    have hp := List.prod_eq_zero (List.mem_map.mpr ⟨r,hr,h₀⟩)
    rw [hp] at he
    exact lt_asymm hg he
  have hw' := hs.resolve_right (fun ⟨r,hr,hh⟩ => hn r hr hh)
  refine ⟨fun r hr => ?_,?_⟩
  · simpa only [hw',zero_add] using (hf r hr).lt_of_ne (hn r hr).symm
  · simpa [hw'] using he

end

end DecimalFixedPoint.PolyTail

