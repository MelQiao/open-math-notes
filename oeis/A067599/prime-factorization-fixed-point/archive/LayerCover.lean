import CardCover
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Lemmas

/-! # Successively avoiding congruence classes with several powers of the new prime -/

namespace DecimalFixedPoint.Span
open Finset Rays

variable {P : ℕ → ℕ → Prop} {period : ℕ → ℕ}

private theorem one_layer (h : Classes P period) (F : Finset ℕ) (r : ℕ → ℕ) (t c : ℕ)
    (hr : ∀ f ∈ F, 0 < r f ∧ r f ∣ period f ∧ (r f).Coprime c)
    (hc : (∑ f ∈ F, (r f : ℚ)⁻¹) < 1) :
    ∃ i, ∀ f ∈ F, ¬ P f (t+c*i) := by
  classical
  let w := ∏ f ∈ F, r f
  have hw : 0 < w := prod_pos fun f hf => (hr f hf).1
  have hdiv (f) (hf : f ∈ F) : r f ∣ w := dvd_prod_of_mem r hf
  let A (f : ℕ) := (range w).filter fun i => P f (t+c*i)
  have bound (f) (hf : f ∈ F) : (A f).card ≤ w / r f := by
    rw [← card_range (w/r f)]
    apply card_le_card_of_injOn (fun i => i / r f)
    · intro i hi
      apply mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul (hr f hf).1,Nat.div_mul_cancel (hdiv f hf)]
      exact mem_range.mp (mem_filter.mp hi).1
    · intro i hi j hj he
      have h₁ := h.same (mem_filter.mp hi).2 (mem_filter.mp hj).2
      have h₂ := Nat.ModEq.cancel_left_of_coprime (hr f hf).2.2.gcd_eq_one
        (h₁.of_dvd (hr f hf).2.1)
      change i / r f = j / r f at he
      change i % r f = j % r f at h₂
      exact (Nat.div_add_mod i (r f)).symm.trans (by rw [he,h₂,Nat.div_add_mod])
  have hsmall : ∑ f ∈ F, w / r f < w := by
    have he : (↑(∑ f ∈ F, w / r f) : ℚ) = (w : ℚ) * (∑ f ∈ F, (r f : ℚ)⁻¹) := by
      rw [Nat.cast_sum,mul_sum]
      apply sum_congr rfl
      intro f hf
      have h₀ := (hr f hf).1
      rw [Nat.cast_div (hdiv f hf) (by positivity),div_eq_mul_inv]
    have hw' : (0 : ℚ) < w := by exact_mod_cast hw
    have ht : (↑(∑ f ∈ F, w / r f) : ℚ) < (w : ℚ) := by
      rw [he]
      exact mul_lt_of_lt_one_right hw' hc
    exact_mod_cast ht
  by_contra! hall
  have hs : range w ⊆ F.biUnion A := by
    intro i hi
    obtain ⟨f,hf,hp⟩ := hall i
    exact mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨hi,hp⟩⟩
  have hb := (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum bound))
  rw [card_range] at hb
  exact hsmall.not_ge hb

/-- A stage can use any part of each new period coprime to all earlier periods.
The reciprocal sums are required separately, without any bound on the number of stages. -/
theorem Classes.layers (h : Classes P period) (F : Finset ℕ) (rank r : ℕ → ℕ)
    (hr : ∀ f ∈ F, 0 < rank f → 0 < r f ∧ r f ∣ period f)
    (hcop : ∀ f ∈ F, ∀ g ∈ F, rank g < rank f → (r f).Coprime (max 1 (period g)))
    (hcost : ∀ j, 0 < j → (∑ f ∈ F.filter (fun f => rank f = j), (r f : ℚ)⁻¹) < 1)
    (hbase : ∃ t, ∀ f ∈ F, rank f = 0 → ¬ P f t) :
    ∃ t, ∀ f ∈ F, ¬ P f t := by
  have step (k : ℕ) : ∃ t, ∀ f ∈ F, rank f ≤ k → ¬ P f t := by
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      obtain ⟨t,ht⟩ := ih
      let old := F.filter fun f => rank f ≤ k
      let c := ∏ g ∈ old, max 1 (period g)
      obtain ⟨i,hi⟩ := one_layer h _ r t c (fun f hf => by
        obtain ⟨hf,hk⟩ := mem_filter.mp hf
        exact ⟨(hr f hf (by omega)).1,(hr f hf (by omega)).2,
          Nat.Coprime.prod_right fun g hg =>
            hcop f hf g (mem_filter.mp hg).1 (by have := (mem_filter.mp hg).2; omega)⟩)
        (hcost (k+1) k.succ_pos)
      refine ⟨t+c*i,fun f hf hk hh => ?_⟩
      rcases hk.eq_or_lt with he|hl
      · exact hi f (mem_filter.mpr ⟨hf,he⟩) hh
      · have hfo : f ∈ old := mem_filter.mpr ⟨hf,Nat.le_of_lt_succ hl⟩
        have hd : period f ∣ c := by
          have hd' := dvd_prod_of_mem (fun g => max 1 (period g)) hfo
          rwa [max_eq_right (show 1 ≤ period f from h.positive hh)] at hd'
        exact ht f hf (Nat.le_of_lt_succ hl) (h.back (dvd_mul_of_dvd_left hd i) hh)
  obtain ⟨t,ht⟩ := step (F.sup rank)
  exact ⟨t,fun f hf => ht f hf (le_sup (f := rank) hf)⟩

theorem layered_progression (s : Series) (hs : s = first ∨ s = second)
    (F : Finset ℕ) (rank r : ℕ → ℕ)
    (hr : ∀ f ∈ F, 0 < rank f → 0 < r f ∧ r f ∣ cycle s f)
    (hcop : ∀ f ∈ F, ∀ g ∈ F, rank g < rank f → (r f).Coprime (max 1 (cycle s g)))
    (hcost : ∀ j, 0 < j → (∑ f ∈ F.filter (fun f => rank f = j), (r f : ℚ)⁻¹) < 1)
    (hbase : ∃ t, ∀ f ∈ F, rank f = 0 → ¬ hits s f t) :
    ∃ a w, a < w ∧ ∀ i, ∀ f ∈ F, 1 < f → ¬ f ∣ s.term (a+w*i) := by
  have hint : ∀ i, s.b ∣ s.num i := by
    rcases hs with rfl|rfl
    · exact first_integral
    · exact second_integral
  have hd : 0 < s.d := by rcases hs with rfl|rfl <;> decide
  obtain ⟨t,ht⟩ := (divisors hint hd).layers F rank r hr hcop hcost hbase
  exact extend hint hd (u := t) fun f hf h₁ h₂ => ht f hf ⟨h₁,h₂⟩

/-- The small layers may start from any fixed table of at most 2^20 divisors. -/
theorem bounded_layered (s : Series) (hs : s = first ∨ s = second)
    (F : Finset ℕ) (rank r : ℕ → ℕ)
    (hr : ∀ f ∈ F, 0 < rank f → 0 < r f ∧ r f ∣ cycle s f)
    (hcop : ∀ f ∈ F, ∀ g ∈ F, rank g < rank f → (r f).Coprime (max 1 (cycle s g)))
    (hcost : ∀ j, 0 < j → (∑ f ∈ F.filter (fun f => rank f = j), (r f : ℚ)⁻¹) < 1)
    (hbase : (F.filter fun f => rank f = 0).card ≤ 1048576) :
    ∃ a w, a < w ∧ ∀ i, ∀ f ∈ F, 1 < f → ¬ f ∣ s.term (a+w*i) := by
  obtain ⟨t,w,_,ht⟩ := arbitrary_divisors s hs _ hbase
  exact layered_progression s hs F rank r hr hcop hcost
    ⟨t+w*0, fun f hf h hh => ht 0 f (mem_filter.mpr ⟨hf,h⟩) hh.1 hh.2⟩

end DecimalFixedPoint.Span
