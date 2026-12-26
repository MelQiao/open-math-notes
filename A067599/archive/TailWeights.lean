import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # Ordered suffix weights force the position vectors to lie on a rational ray -/

namespace DecimalFixedPoint.TailWeights
open Finset

/-- The maximum on the product side occurs either at the leading term or
at one block followed by its suffix of decimal shifts. -/
def Fits (s : ℕ) (x m : ℕ → ℚ) : Prop :=
  (∀ i < s, 0 ≤ m i ∧ x i ≤ m i) ∧
  ((∑ i ∈ range s, m i) ≤ ∑ i ∈ range s, x i ∨
    ∃ k < s, (∑ i ∈ range s, m i) ≤ m k + ∑ i ∈ range s, if k < i then x i else 0)

theorem no_inversion {s i j : ℕ} {x m : ℕ → ℚ} (hf : Fits s x m)
    (hij : i < j) (hj : j < s) (hi : 0 < x i) (hn : x j < 0) : False := by
  obtain ⟨hb,h | ⟨k,hk,h⟩⟩ := hf
  · apply (not_lt_of_ge h)
    exact sum_lt_sum (fun a ha => (hb a (mem_range.mp ha)).2)
      ⟨j,mem_range.mpr hj,hn.trans_le (hb j hj).1⟩
  · apply (not_lt_of_ge h)
    let f (a : ℕ) := (if a = k then m a else 0) + (if k < a then x a else 0)
    have he : (∑ a ∈ range s, f a) =
        m k + ∑ a ∈ range s, if k < a then x a else 0 := by
      simp only [f, sum_add_distrib, sum_ite_eq', if_pos (mem_range.mpr hk)]
    rw [← he]
    apply sum_lt_sum
    · intro a ha
      obtain ⟨h₁,h₂⟩ := hb a (mem_range.mp ha)
      rcases lt_trichotomy a k with h'|rfl|h'
      · simpa [f,h'.ne,not_lt_of_ge h'.le] using h₁
      · simp [f]
      · simpa [f,h'.ne',h'] using h₂
    · by_cases h' : k < j
      · exact ⟨j,mem_range.mpr hj,by simpa [f,h'.ne',h'] using hn.trans_le (hb j hj).1⟩
      · have h'' := hij.trans_le (not_lt.mp h')
        exact ⟨i,mem_range.mpr (hij.trans hj),by
          simpa [f,h''.ne,not_lt_of_ge h''.le] using hi.trans_le (hb i (hij.trans hj)).2⟩

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

private theorem normal {u v : E} (h : u ∉ Submodule.span ℚ ({v} : Set E)) :
    ∃ f : E →ₗ[ℚ] ℚ, 0 < f u ∧ f v = 0 := by
  obtain ⟨f,hu,hv⟩ := Submodule.exists_le_ker_of_notMem h
  have h₀ : f v = 0 := hv (Submodule.subset_span (Set.mem_singleton v))
  refine ⟨f u • f,?_,?_⟩
  · simpa [pow_two] using sq_pos_of_ne_zero hu
  · simp [h₀]

/-- If every rational weight satisfies the degree test, two nonzero position
vectors in their original order must be positive rational multiples. -/
theorem rational_ray {s i j : ℕ} (v : ℕ → E) (hij : i < j) (hj : j < s)
    (hi₀ : v i ≠ 0) (hj₀ : v j ≠ 0)
    (hw : ∀ f : E →ₗ[ℚ] ℚ, ∃ m, Fits s (fun k => f (v k)) m) :
    ∃ c : ℚ, 0 < c ∧ c • v i = v j := by
  have ht (f : E →ₗ[ℚ] ℚ) (hi : 0 < f (v i)) (hn : f (v j) < 0) : False := by
    obtain ⟨m,hm⟩ := hw f
    exact no_inversion hm hij hj hi hn
  have hd : v j ∈ Submodule.span ℚ ({v i} : Set E) := by
    by_contra h
    have h' : v i ∉ Submodule.span ℚ ({v j} : Set E) := by
      intro hh
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hh
      have h₀ : c ≠ 0 := by
        rintro rfl
        exact hi₀ (by rw [← hc, zero_smul])
      exact h (Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [← hc,inv_smul_smul₀ h₀]⟩)
    obtain ⟨f,hf,hf'⟩ := normal h'
    obtain ⟨g,hg,hg'⟩ := normal h
    exact ht (f-g) (by simp [hg',hf]) (by simp [hf',hg])
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hd
  refine ⟨c,?_,hc⟩
  rcases lt_trichotomy c 0 with h|rfl|h
  · obtain ⟨f,hf,_⟩ := normal (v := (0 : E)) (u := v i) (by simpa using hi₀)
    exact (ht f hf (by rw [← hc,map_smul,smul_eq_mul]; exact mul_neg_of_neg_of_pos h hf)).elim
  · exact (hj₀ (by rw [← hc,zero_smul])).elim
  · exact h

end DecimalFixedPoint.TailWeights
