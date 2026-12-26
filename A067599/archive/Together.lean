import Mixed

/-!
# Simultaneous restrictions on possible factors of a quotient
-/

namespace DecimalFixedPoint.Span

open Rays

variable {s : Series} {F : Finset ℕ} {t i k L : ℕ}

def Free (s : Series) (F : Finset ℕ) (u : ℕ) : Prop :=
  (∀ f ∈ F, 1 < f → ¬f ∣ s.term u) ∧
  (∀ f, f ∣ s.term u → 1 < f → 10^13 < f) ∧
  (∀ k, 0 < k → k ≤ 1572864 → Nat.Coprime (s.term u) (s.term (u+k)))

private theorem small_gap (hint : ∀ i, s.b ∣ s.num i)
    (hp : 0 < s.step) (hk : 0 < k) (hl : k ≤ 1572864)
    (hn : ¬Nat.Coprime (s.term i) (s.term (i+k))) :
    ∃ f, f ≤ 10^(s.step*1572864) ∧ Basic s f ∧ hits s f i := by
  let f := Nat.gcd (s.term i) (s.term (i+k))
  have h₁ : f ∣ s.term i := Nat.gcd_dvd_left _ _
  have h₂ : f ∣ s.term (i+k) := Nat.gcd_dvd_right _ _
  have he := extract (k := k) ((Nat.dvd_div_iff_mul_dvd (hint i)).mp h₁)
    ((Nat.dvd_div_iff_mul_dvd (hint _)).mp h₂)
  have hv := he.of_dvd (dvd_mul_left f s.b)
  have ht : 1 < 10^(s.step*k) := one_lt_pow₀ (by decide) (Nat.mul_pos hp hk).ne'
  have hu := Nat.le_of_dvd (Nat.sub_pos_of_lt ht) ((Nat.modEq_iff_dvd' ht.le).mp hv.symm)
  have hf : 1 < f := by
    have hpos := Nat.pos_of_dvd_of_pos ((Nat.modEq_iff_dvd' ht.le).mp hv.symm)
      (Nat.sub_pos_of_lt ht)
    have hne : f ≠ 1 := by exact fun h => hn (Nat.coprime_iff_gcd_eq_one.mpr h)
    omega
  have hh : hits s f i := ⟨hf,h₁⟩
  have hc : cycle s f ≤ k := Nat.le_of_dvd hk (cycles.mpr he)
  have he' := Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.mul_le_mul_left s.step hl)
  exact ⟨f,by omega,⟨⟨_,hh⟩,Or.inl (hc.trans hl)⟩,hh⟩

theorem simultaneous (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d) (hp : 0 < s.step)
    (hb : 0 < s.b ∧ s.b ≤ 1572864) (hF : F.card ≤ 84864)
    (hl : Nat.factorial 1572864 ∣ L) (hl' : 0 < L) (hs : safe (s.term t) s.step L) :
    ∃ r w, r < w ∧ ∀ i, Free s F (r+w*i) := by
  classical
  let G := (Finset.range (10^13+10^(s.step*1572864)+1)).filter (Basic s)
  have hg : ∀ g ∈ G, Basic s g := fun g h => (Finset.mem_filter.mp h).2
  obtain ⟨r,w,hr,hu⟩ := mixed_escape hint hd hb hg hF hl hl' hs
  refine ⟨r,w,hr,fun i => ⟨fun f hf => hu i f (Finset.mem_union_right G hf),?_,?_⟩⟩
  · intro f hf hpos
    by_contra! h
    have hv := Nat.minFac_prime (by omega : f ≠ 1)
    have ht := (Nat.minFac_le (by omega : 0 < f)).trans h
    have hh : hits s f.minFac (r+w*i) := ⟨hv.one_lt,(Nat.minFac_dvd f).trans hf⟩
    have hm : f.minFac ∈ G := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (ht.trans (Nat.le_add_right _ _))),⟨⟨_,hh⟩,Or.inr ⟨hv,ht⟩⟩⟩
    exact hu i _ (Finset.mem_union_left F hm) hh.1 hh.2
  · intro k hk hlim
    by_contra h
    obtain ⟨f,hb,hg,hh⟩ := small_gap hint hp hk hlim h
    have hm : f ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hb.trans (Nat.le_add_left _ _))),hg⟩
    exact hu i _ (Finset.mem_union_left F hm) hh.1 hh.2

end DecimalFixedPoint.Span
