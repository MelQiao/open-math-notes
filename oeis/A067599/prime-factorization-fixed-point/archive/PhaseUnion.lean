import PhaseCRT

/-! # Escaping arbitrary finite tables by separating their periods -/

namespace DecimalFixedPoint.Span

open Rays

variable {P k : ℕ} {s : Series}

/-- The prime divisors of k lie entirely inside the set of prime
divisors of P or entirely outside it. -/
def separated (P k : ℕ) : Prop := (∃ j : ℕ, k ∣ P^j) ∨ k.Coprime P

theorem power_separated {p e : ℕ} (hp : p.Prime) : separated P (p^e) := by
  by_cases h : p ∣ P
  · exact Or.inl ⟨e,pow_dvd_pow_of_dvd h _⟩
  · exact Or.inr ((hp.coprime_iff_not_dvd.mpr h).pow_left _)

def splitClean (s : Series) (P : ℕ) : Prop :=
  ∀ j N : ℕ, 0 < N → N.Coprime P →
    ∃ r w, 0 < w ∧ ∀ i, Clean s (r+w*i) (P^j) ∧ Clean s (r+w*i) N

theorem split_of_phases {c a t : ℕ} (hp : 0 < P) (hc : 0 < c) (hd : c ∣ P)
    (hn : ∀ j x : ℕ, Clean s (t+P^j*x) (P^j))
    (hf : ∀ k u : ℕ, k.Coprime P → k ∣ c*u+a → Nat.Coprime (s.term u) (s.term (u+k))) :
    splitClean s P := by
  intro j N hN hNP
  obtain ⟨r,hr⟩ := two_phases (pow_pos hp j) hN hc (hNP.symm.pow_left j)
    (hNP.symm.of_dvd_left hd) a t
  refine ⟨r,P^j*N,Nat.mul_pos (pow_pos hp _) hN,fun i => ⟨?_,?_⟩⟩
  · obtain ⟨x,hx⟩ := (hr i).1
    rw [hx]
    exact hn j x
  intro k hk
  exact hf _ _ (hNP.of_dvd_left hk) (hk.trans (hr i).2)

private theorem combine (P : ℕ) (F : Finset ℕ) :
    ∃ j N : ℕ, 0 < N ∧ N.Coprime P ∧
      ∀ k ∈ F, 0 < k → separated P k → k ∣ P^j ∨ k ∣ N := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0,1,by decide,Nat.coprime_one_left _,by simp⟩
  | @insert k F _ ih =>
    obtain ⟨j,N,hN,hc,hr⟩ := ih
    suffices h : ∃ e M : ℕ, 0 < M ∧ M.Coprime P ∧
        (0 < k → separated P k → k ∣ P^e ∨ k ∣ M) by
      obtain ⟨e,M,hM,hp,hd⟩ := h
      refine ⟨j+e,N*M,Nat.mul_pos hN hM,hc.mul_left hp,?_⟩
      intro l hl h₀ hs
      rw [pow_add]
      rcases Finset.mem_insert.mp hl with rfl|h
      · exact (hd h₀ hs).imp (fun h => dvd_mul_of_dvd_right h _) (fun h => dvd_mul_of_dvd_right h _)
      exact (hr _ h h₀ hs).imp (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_left h _)
    by_cases h : 0 < k ∧ separated P k
    · rcases h with ⟨h,⟨e,he⟩|hc⟩
      · exact ⟨e,1,by decide,Nat.coprime_one_left _,fun _ _ => Or.inl he⟩
      exact ⟨0,k,h,hc,fun _ _ => Or.inr (dvd_refl _)⟩
    exact ⟨0,1,by decide,Nat.coprime_one_left _,fun ha hb => (h ⟨ha,hb⟩).elim⟩

theorem splitClean.gaps (hs : splitClean s P) (F : Finset ℕ) :
    ∃ r w, 0 < w ∧ ∀ i, ∀ k ∈ F, 0 < k → separated P k →
      Nat.Coprime (s.term (r+w*i)) (s.term (r+w*i+k)) := by
  obtain ⟨j,N,hN,hc,hu⟩ := combine P F
  obtain ⟨r,w,hw,hr⟩ := hs j N hN hc
  refine ⟨r,w,hw,fun i k hk h₀ hh => ?_⟩
  exact (hu k hk h₀ hh).elim ((hr i).1 k) ((hr i).2 k)

theorem splitClean.table (hs : splitClean s P) (hint : ∀ j, s.b ∣ s.num j)
    (hd : 0 < s.d) (F : Finset ℕ) :
    ∃ r w, 0 < w ∧ ∀ i, ∀ f ∈ F, 1 < f → separated P (cycle s f) →
      ¬ f ∣ s.term (r+w*i) := by
  classical
  obtain ⟨r,w,hw,hr⟩ := hs.gaps (F.image (cycle s))
  refine ⟨r,w,hw,?_⟩
  intro i f hf h1 hsep hh
  have h₀ := (divisors hint hd).positive (show hits s f (r+w*i) from ⟨h1,hh⟩)
  have hg := hr i _ (Finset.mem_image_of_mem _ hf) h₀ hsep
  have hc := ((((cycles (s:=s) (f:=f)).mp (dvd_refl _)).mul_left
    (10^(s.d+s.step*(r+w*i)))).mul_left s.c).add_right 1
  rw [mul_one,← pow_add,add_assoc s.d,← mul_add] at hc
  have hx : f ∣ s.term (r+w*i+cycle s f) :=
    (Nat.dvd_div_iff_mul_dvd (hint _)).mpr ((hc.dvd_iff (dvd_refl _)).mpr
      ((Nat.dvd_div_iff_mul_dvd (hint _)).mp hh))
  exact h1.ne' ((hg.of_dvd_left hh).eq_one_of_dvd hx)

end DecimalFixedPoint.Span
