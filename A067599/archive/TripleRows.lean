import TripleCharge

/-! # Three rows of the progression, with arbitrary finite digit sets -/

namespace DecimalFixedPoint.Triple

open Finset OeisA67599 Progression

private theorem pow_row {p n : ℕ} {S : Finset ℕ} {F : ℕ → ℕ}
    (hp : p.Prime) (hn : 0 < n) (hF : ∀ i ∈ S, 0 < F i)
    (hd : p^n ∣ S.lcm F) : ∃ i ∈ S, p^n ∣ F i := by
  induction S using Finset.induction_on with
  | empty =>
    have h1 : p^n = 1 := Nat.eq_one_of_dvd_one (by simpa using hd)
    have ht : 1 < p^n := one_lt_pow₀ hp.one_lt hn.ne'
    omega
  | @insert j S hj ih =>
    simp only [forall_mem_insert] at hF
    have hL : S.lcm F ≠ 0 := lcm_ne_zero_iff.mpr (fun i hi => (hF.2 i hi).ne')
    have hL' : (insert j S).lcm F ≠ 0 := lcm_ne_zero_iff.mpr (by
      simp only [forall_mem_insert]
      exact ⟨hF.1.ne',fun i hi => (hF.2 i hi).ne'⟩)
    have hval := (hp.pow_dvd_iff_le_factorization hL').mp hd
    rw [lcm_insert] at hval
    change n ≤ (Nat.lcm (F j) (S.lcm F)).factorization p at hval
    rw [Nat.factorization_lcm hF.1.ne' hL, Finsupp.sup_apply] at hval
    rcases le_max_iff.mp hval with h|h
    · exact ⟨j,mem_insert_self ..,(hp.pow_dvd_iff_le_factorization hF.1.ne').mpr h⟩
    obtain ⟨i,hi,he⟩ := ih hF.2 ((hp.pow_dvd_iff_le_factorization hL).mpr h)
    exact ⟨i,mem_insert_of_mem hi,he⟩

variable {S : Finset ℕ} {T : ℕ → Finset ℕ} {s : ℕ}

noncomputable def row (T : ℕ → Finset ℕ) (m : ℕ) := (T m).lcm (term m)

private theorem term_pos {m d : ℕ} (hd : fits m d) : 0 < term m d := by
  have he : (m-10)*term m d = 10*a m*10^d+1 := Nat.mul_div_cancel' hd
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,mul_zero] at he
  omega

theorem row_pos {m : ℕ} (hd : ∀ d ∈ T m, fits m d) : 0 < row T m :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun d h => (term_pos (hd d h)).ne')

theorem row_product (ha : ∀ m ∈ S, Marked (a m))
    (hi : Set.InjOn a ↑S) (hd : ∀ m ∈ S, ∀ d ∈ T m, fits m d)
    (hs : ∀ m ∈ S, ∀ d ∈ T m, 1+3*(d+1) < s^3) :
    S.prod (row T) ∣ (S.lcm (row T))^2 *
      ∏ i ∈ S, ∏ j ∈ S, ∏ k ∈ S, mesh (a i) (a j) (a k) s := by
  apply charge_prod (fun i h => row_pos (hd i h)) (fun i j k => mesh_pos ..)
  intro i hir j hjr k hkr hij hik hjk p n hp h₁ h₂ h₃
  by_cases hn : n = 0
  · simp [hn]
  have hit (m : ℕ) (hm : m ∈ S) (h : p^n ∣ row T m) :
      ∃ d ∈ T m, p^n ∣ a m*10^(d+1)+1 := by
    obtain ⟨d,hdi,hq⟩ := pow_row hp (Nat.pos_of_ne_zero hn)
      (fun d hdi => term_pos (hd m hm d hdi)) h
    exact ⟨d,hdi,term_hit (hd m hm d hdi) hq⟩
  obtain ⟨d,hd',hD⟩ := hit i hir h₁
  obtain ⟨e,he',hE⟩ := hit j hjr h₂
  obtain ⟨f,hf',hF⟩ := hit k hkr h₃
  apply mesh_dvd (ha i hir) (ha j hjr) (ha k hkr)
    (fun e => hij (hi hir hjr e)) (fun e => hik (hi hir hkr e))
    (fun e => hjk (hi hjr hkr e)) hD hE hF
  have := hs i hir d hd'
  have := hs j hjr e he'
  have := hs k hkr f hf'
  omega

end DecimalFixedPoint.Triple
