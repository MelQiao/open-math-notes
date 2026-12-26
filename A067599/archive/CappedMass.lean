import PeriodCost

/-! # Sensitivity of the clipped normalization in the sieve -/

namespace DecimalFixedPoint.Sieve

open Finset

variable {ι : Type*} {I : Finset ι} {x y ρ : ι → ℝ}

private theorem product_loss (I : Finset ι) (z e : ι → ℝ)
    (hz : ∀ i ∈ I, 0 ≤ z i)
    (he : ∀ i ∈ I, 0 ≤ e i)
    (hl : ∀ i ∈ I, 1 - z i ≤ e i) :
    1 - ∏ i ∈ I, z i ≤ ∑ i ∈ I, e i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [forall_mem_insert] at hz he hl
    rw [prod_insert hi,sum_insert hi]
    have h := ih hz.2 he.2 hl.2
    have hn := sum_nonneg he.2
    by_cases hp : 1 ≤ z i
    · have h' := mul_le_mul_of_nonneg_right hp (prod_nonneg hz.2)
      linarith only [h,h',he.1]
    · have h' := mul_le_mul_of_nonneg_left h hz.1
      have h'' := mul_le_mul_of_nonneg_right (not_le.mp hp).le hn
      linarith only [h',h'',hl.1]

private theorem cap (a b c : ℝ) (hc : c ≤ 1/2) :
    0 ≤ (1-min a c)/(1-min b c) ∧
    1-(1-min a c)/(1-min b c) ≤ 2*|a-b| := by
  have h1 : 1/2 ≤ 1-min a c := by linarith only [min_le_right a c,hc]
  have h2 : 1/2 ≤ 1-min b c := by linarith only [min_le_right b c,hc]
  have h3 : 0 < 1-min b c := by linarith
  refine ⟨div_nonneg (by linarith) h3.le,?_⟩
  have h : min a c - min b c ≤ |a-b| := by
    rcases le_total b c with hb | hb
    · rw [min_eq_left hb]
      linarith only [min_le_left a c,le_abs_self (a-b)]
    · rw [min_eq_right hb]
      exact (sub_nonpos.mpr (min_le_right a c)).trans (abs_nonneg _)
  have ht := mul_le_mul_of_nonneg_left h2 (abs_nonneg (a-b))
  rw [sub_le_comm,le_div_iff₀ h3]
  linarith only [h,ht]

noncomputable def mass (I : Finset ι) (ρ x : ι → ℝ) : ℝ :=
  1 / ∏ i ∈ I, (1-min (x i) (ρ i))

private theorem pos {x : ι → ℝ} (h : ∀ i ∈ I, ρ i ≤ 1/2) :
    0 < mass I ρ x := by
  apply one_div_pos.mpr
  exact prod_pos (fun i hi => by linarith only [min_le_right (x i) (ρ i),h i hi])

/-- Both points survived. Only changed forbidden proportions incur a cost. -/
theorem capped_loss (h : ∀ i ∈ I, ρ i ≤ 1/2) :
    mass I ρ x - mass I ρ y ≤ mass I ρ x * (∑ i ∈ I, 2*|x i-y i|) := by
  have ht := product_loss I
    (fun i => (1-min (x i) (ρ i))/(1-min (y i) (ρ i)))
    (fun i => 2*|x i-y i|)
    (fun i hi => (cap _ _ _ (h i hi)).1) (fun i _ => by positivity)
    (fun i hi => (cap _ _ _ (h i hi)).2)
  have hx : 0 < mass I ρ x := pos h
  have he : mass I ρ y / mass I ρ x =
      ∏ i ∈ I, (1-min (x i) (ρ i))/(1-min (y i) (ρ i)) := by
    rw [prod_div_distrib,mass,mass,div_div_eq_mul_div,div_one,div_mul_eq_mul_div,one_mul]
  rw [←he] at ht
  have hh := mul_le_mul_of_nonneg_left ht hx.le
  rwa [mul_sub,mul_one,mul_div_cancel₀ _ hx.ne'] at hh

theorem root_loss {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a-Real.sqrt b)^2 ≤ |a-b| := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  rcases le_total b a with h | h
  · have h3 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg b)
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [h1,h2,h3]
  · have h3 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg a)
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [h1,h2,h3]

end DecimalFixedPoint.Sieve
