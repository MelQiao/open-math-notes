import CubicEval

/-! # A failed height bound forces a quotient of degree at most one -/

namespace DecimalFixedPoint.PolyTail

open Polynomial OeisA67599

variable {m Y q R : ℕ} {i j : Block} {l : List Block}

noncomputable def lineTarget (A R : ℕ) (l : List Block) : ℝ[X] :=
  C (scale l:ℝ) + X*(C ((R:ℝ)*((scale l:ℝ)*widths l))*code A (entries l))

theorem affine_forced (h : Ready Y l) (ho : Ordered m (ps l++[q]))
    (hf : a (m*(ps l).prod*q) = m*(ps l).prod*q)
    (hl : 0 < l.length) (hr : 1 ≤ R)
    (he : shift q = R*Y) (hu : (2*height m (a m) l)^3*R < 10*Y) :
    ∃ u v : ℝ, lineTarget (a m) R l = divisor m l * (C u*X+C v) := by
  let H : ℝ := height m (a m) l
  have hh : 1 ≤ H := by unfold H;exact_mod_cast (show 1 ≤ height m (a m) l from h.height_pos _ _)
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hu' : (2*H)^3*R < ((↑(10*Y)):ℝ) := by unfold H;exact_mod_cast hu
  have hh' : 1 ≤ 2*H := by linarith only [hh]
  have hz : 2*H < ((↑(10*Y)):ℝ) := by
    have ht : 2*H ≤ (2*H)^3 := by
      simpa using (pow_le_pow_right₀ hh' (show 1 ≤ 3 by decide))
    exact (ht.trans (le_mul_of_one_le_right
      (zero_le_one.trans (hh'.trans ht)) hr')).trans_lt hu'
  have hc : Cap (lineTarget (a m) R l) ((R:ℝ)*H) := by
    have ht := scale_cap (h.code_cap (a m))
      (a := scale l) (H := H) (by unfold H;exact_mod_cast h.total m (a m)) 1 hr
      (show 1 ≤ 1 from le_rfl)
    simpa only [Nat.cast_one,one_mul,mul_one,pow_one,lineTarget] using ht
  have hv : Hit (divisor m l) (lineTarget (a m) R l) (10*Y) := by
    have ht := hit h ho hf (show 1*(10*shift q) = R*(10*Y)^1 by rw [he];ring)
    simpa only [Nat.cast_one,one_mul,pow_one,lineTarget] using ht
  have hm := (by decide : 0 < 2).trans_le ho.cofactor
  have hn : (m:ℝ)*tops l ≠ 0 := by exact_mod_cast (Nat.mul_pos hm h.pos.1).ne'
  have hd : (divisor m l).natDegree = l.length := by
    rw [h.den_eq hm,natDegree_C_mul hn,den_degree (by simpa using hl),
      offsets_length,entries_length]
  have hd' : (lineTarget (a m) R l).natDegree ≤ l.length+1 := by
    apply natDegree_add_le_of_degree_le (by rw [natDegree_C];omega)
    apply natDegree_mul_le.trans
    rw [natDegree_X,add_comm 1]
    have ht := code_degree (a m) (entries l)
    rw [offsets_length,entries_length] at ht
    exact Nat.add_le_add_right ((natDegree_C_mul_le _ _).trans ht) _
  have hz' : 2*((R:ℝ)*H)*(2*H)^2 < ((↑(10*Y)):ℝ) := by linarith only [hu']
  obtain ⟨Q,hQ⟩ := force (h.divisor_cap m (a m)) hc hv (hh'.trans hz.le)
    (by omega) hz hh' hz' (by omega)
  have hdQ : Q.natDegree ≤ 1 := by
    by_cases hq : Q = 0
    · simp [hq]
    have hd₀ : divisor m l ≠ 0 := by
      intro hd₀
      rw [hd₀,natDegree_zero] at hd
      omega
    rw [hQ,natDegree_mul hd₀ hq,hd] at hd'
    omega
  obtain ⟨u,v,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hdQ
  exact ⟨u,v,hQ⟩

theorem evaluated (h : Ready Y l) (ho : Ordered m (ps l++[q]))
    (hf : a (m*(ps l).prod*q) = m*(ps l).prod*q)
    (hl : 0 < l.length) (hr : 1 ≤ R)
    (he : shift q = R*Y) (hu : (2*height m (a m) l)^3*R < 10*Y) :
    ∃ d e : ℝ, ∀ t : ℝ,
      (divisor m l).eval (10*Y*t)*(d+e*t) =
        (scale l:ℝ)*(1+(10:ℝ)*shift q*t*
          (widths l*(code (a m) (entries l)).eval (10*Y*t))) := by
  obtain ⟨u,v,hv⟩ := affine_forced h ho hf hl hr he hu
  refine ⟨v,u*(10*Y),fun t => ?_⟩
  have ht := congrArg (eval (10*(Y:ℝ)*t)) hv
  simp only [lineTarget,eval_add,eval_mul,eval_C,eval_X] at ht
  rw [he,Nat.cast_mul]
  linear_combination -ht

end DecimalFixedPoint.PolyTail
