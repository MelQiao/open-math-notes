import MixNear
import MixTenth
import Mathlib.Data.Nat.Squarefree

/-! # Simultaneous avoidance of squarefree periods and prime power periods -/

namespace DecimalFixedPoint.Span.Tenth

open Rays

/-- Periods supported on 2 and 5, or having at most one of each of 2 and 5. -/
def Shape (k : ℕ) : Prop :=
  (∃ j : ℕ, k ∣ 10^j) ∨ (∃ u : ℕ, u.Coprime 10 ∧ k ∣ 10*u)

theorem of_squarefree {k : ℕ} (hk : Squarefree k) : Shape k := by
  refine Or.inr ⟨k / k.gcd 10, Nat.coprime_div_gcd_of_squarefree hk (by decide), ?_⟩
  have h := mul_dvd_mul (Nat.gcd_dvd_right k 10) (dvd_refl (k / k.gcd 10))
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)] at h
  exact h

theorem of_power {p : ℕ} (hp : p.Prime) (e : ℕ) : Shape (p^e) := by
  by_cases h : p ∣ 10
  · exact Or.inl ⟨e,pow_dvd_pow_of_dvd h _⟩
  exact Or.inr ⟨_,(hp.coprime_iff_not_dvd.mpr h).pow_left e,dvd_mul_left _ _⟩

private theorem combine (F : Finset ℕ) :
    ∃ j N : ℕ, N.Coprime 10 ∧ ∀ k ∈ F, Shape k → k ∣ 10^j ∨ k ∣ 10*N := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0,1,Nat.coprime_one_left _,by simp⟩
  | @insert k F _ ih =>
    obtain ⟨j,N,hc,hF⟩ := ih
    suffices h : ∃ e u : ℕ, u.Coprime 10 ∧ (Shape k → k ∣ 10^e ∨ k ∣ 10*u) by
      obtain ⟨e,u,hu,hk⟩ := h
      refine ⟨j+e,N*u,hc.mul_left hu,?_⟩
      intro l hl hs
      rw [pow_add]
      rcases Finset.mem_insert.mp hl with rfl|h
      · exact (hk hs).imp (fun hd => dvd_mul_of_dvd_right hd _)
          (fun hd => hd.trans (Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)))
      exact (hF l h hs).imp (fun hd => dvd_mul_of_dvd_left hd _)
        (fun hd => hd.trans (Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)))
    by_cases h : Shape k
    · rcases h with ⟨e,he⟩|⟨u,hu,hd⟩
      · exact ⟨e,1,Nat.coprime_one_left _,fun _ => Or.inl he⟩
      exact ⟨0,u,hu,fun _ => Or.inr hd⟩
    exact ⟨0,1,Nat.coprime_one_left _,fun hh => (h hh).elim⟩

theorem table (F : Finset ℕ) :
    ∃ r w : ℕ, 0 < w ∧ ∀ i, ∀ f ∈ F, 1 < f → Shape (cycle second f) →
      ¬ f ∣ second.term (r+w*i) := by
  classical
  obtain ⟨j,N,hN,hF⟩ := combine (F.image (cycle second))
  have hp : 0 < N := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at hN
    exact (by decide : ¬ Nat.Coprime 0 10) hN
  have hc := (cert.2.2.1.mul_left hN).symm
  obtain ⟨r,hr⟩ := two_phases (pow_pos (by decide : 0 < (10:ℕ)) (j+7))
    (Nat.mul_pos cert.2.1 hp) (by decide : 0 < (10:ℕ)) (hc.pow_left _) hc 7 1
  refine ⟨r,10^(j+7)*(M*N),by have := cert.2.1; positivity,?_⟩
  intro i f hf h₁ hs hd
  obtain ⟨⟨x,hx⟩,hn⟩ := hr i
  rcases hF _ (Finset.mem_image_of_mem _ hf) hs with h|h
  · rw [hx] at hd
    exact h₁.ne' (near x ⟨h₁,hd⟩ (h.trans (pow_dvd_pow _ (Nat.le_add_right j 7))))
  apply h₁.ne'
  apply far _ hn hd h
  rw [hx]
  simpa only [add_zero] using (Nat.ModEq.refl 1 (n:=10^7)).add
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left
      (pow_dvd_pow 10 (Nat.le_add_left 7 j)) x))

theorem squarefree_and_powers (F : Finset ℕ) :
    ∃ r w : ℕ, 0 < w ∧ ∀ i, ∀ f ∈ F, 1 < f →
      (Squarefree (cycle second f) ∨ (∃ p e : ℕ, p.Prime ∧ cycle second f = p^e)) →
      ¬ f ∣ second.term (r+w*i) := by
  obtain ⟨r,w,hw,hr⟩ := table F
  refine ⟨r,w,hw,?_⟩
  rintro i f hf h₁ (hs|⟨p,e,hp,he⟩)
  · exact hr i f hf h₁ (of_squarefree hs)
  exact hr i f hf h₁ (by rw [he];exact of_power hp e)

#print axioms table
#print axioms squarefree_and_powers

end DecimalFixedPoint.Span.Tenth
