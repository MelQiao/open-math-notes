import OrderSupport

/-! # Simultaneous avoidance of old terms and primes with unsuitable orders -/

namespace DecimalFixedPoint.Span

open Finset Rays

variable {s : Series} {K P t : ℕ} {Z : Finset ℕ}

/-- The support is fixed before the old indices or the finite test set are given. -/
def narrow (s : Series) (t K P : ℕ) : Prop :=
  ∀ Z : Finset ℕ, (insert t Z).card ≤ K → ∀ F : Finset ℕ,
    ∃ r w : ℕ, 0 < w ∧ ∀ i,
      (∀ z ∈ insert t Z, (s.term (r+w*i)).Coprime (s.term z)) ∧
      ∀ p ∈ F, p.Prime → p ∣ s.term (r+w*i) →
        1 < offsetOrder s t p ∧ offsetOrder s t p ∣ P^w

theorem Support.narrow (hP : Support s t K P) (hint : ∀ i, s.b ∣ s.num i)
    (hd : 0 < s.d) : narrow s t K P := by
  intro Z hZ F
  let T := F ∪ (insert t Z).biUnion fun z => (s.term z).primeFactors
  let W := ∏ p ∈ T, max 1 (cycle s p)
  have hw : 0 < W := prod_pos fun _ _ => lt_of_lt_of_le (by decide) (le_max_left _ _)
  obtain ⟨u,hu,hv⟩ := move_periods hZ t P hw
  have hc := divisors hint hd
  have prior (p i : ℕ) (hp : p ∈ T) (hp' : p.Prime) (hh : p ∣ s.term (t+u+W*i)) :
      cycle s p ∣ W ∧ hits s p (t+u) := by
    have hx : hits s p (t+u+W*i) := ⟨hp'.one_lt,hh⟩
    have hd' := dvd_prod_of_mem (fun f => max 1 (cycle s f)) hp
    rw [max_eq_right (show 1 ≤ cycle s p from hc.positive hx)] at hd'
    exact ⟨hd',hc.back (dvd_mul_of_dvd_left hd' i) hx⟩
  have old (i z : ℕ) (hz : z ∈ insert t Z) :
      (s.term (t+u+W*i)).Coprime (s.term z) := by
    apply Nat.coprime_of_dvd
    intro p hp hh hh'
    have hmem : p ∈ T := mem_union.mpr (Or.inr (mem_biUnion.mpr
      ⟨z,hz,Nat.mem_primeFactors.mpr ⟨hp,hh',term_ne_zero hint z⟩⟩))
    obtain ⟨hm,hx⟩ := prior p i hmem hp hh
    have hy : hits s p z := ⟨hp.one_lt,hh'⟩
    have he := hc.same (t:=0) (x:=t+u) (y:=z) (by simpa using hx) (by simpa using hy)
    obtain ⟨ha,hb⟩ := hv z hz _ hm he
    obtain ⟨q,hq,hq',e,he',hn⟩ := hP.selects p hp (hc.back ha hx).2
    exact hn (hb q e hq' hq he')
  refine ⟨t+u,W,hw,fun i => ⟨old i,?_⟩⟩
  intro p hp hp' hh
  obtain ⟨hm,hx⟩ := prior p i (mem_union.mpr (Or.inl hp)) hp' hh
  have hn := (offset_dvd hint hx.2 (P^W)).mpr (hm.trans hu)
  refine ⟨?_,hn⟩
  have hl := Nat.pos_of_dvd_of_pos hn (pow_pos hP.pos W)
  by_contra! he
  have h1 := (offset_dvd hint hx.2 1).mp (dvd_of_eq (le_antisymm he hl))
  rw [mul_one] at h1
  exact hp'.not_dvd_one ((old i t (mem_insert_self _ _)).gcd_eq_one ▸
    (Nat.dvd_gcd hh (hc.back h1 hx).2) : p ∣ 1)

end DecimalFixedPoint.Span
