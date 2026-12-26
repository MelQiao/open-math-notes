import IndexBundle
import FewCover

/-! # Avoiding all prime factors of old terms, regardless of their sizes -/

namespace DecimalFixedPoint.Span

open Finset Rays

variable {K t : ℕ} {s : Series} {S : Finset ℕ}

/-- A bound on the number of indices suffices, even when each one
represents an arbitrarily large group of prime divisors. -/
theorem avoid_terms (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d)
    (hs : safe (s.term t) s.step (mass K)) (hS : S.card ≤ K) :
    ∃ r w, r < w ∧ ∀ i, ∀ z ∈ S, (s.term (r+w*i)).Coprime (s.term z) := by
  let F := S.biUnion fun z => (s.term z).primeFactors
  let W := ∏ p ∈ F, max 1 (cycle s p)
  have hw : 0 < W := prod_pos fun _ _ => lt_of_lt_of_le (by decide) (le_max_left _ _)
  obtain ⟨u,hu⟩ := anchor_periods hS t hw
  have hc := divisors hint hd
  have free (p : ℕ) (hp : p ∈ F) (hp' : 1 < p) (hh : p ∣ s.term (t+u)) : False := by
    obtain ⟨z,hz,hp₀⟩ := mem_biUnion.mp hp
    have hx : hits s p (t+u) := ⟨hp',hh⟩
    have hy : hits s p z := ⟨hp',Nat.dvd_of_mem_primeFactors hp₀⟩
    have hcy : cycle s p ∣ W := by
      have h := dvd_prod_of_mem (fun q => max 1 (cycle s q)) hp
      rwa [max_eq_right (show 1 ≤ cycle s p from hc.positive hx)] at h
    have he := hc.same (t:=0) (x:=t+u) (y:=z) (by simpa using hx) (by simpa using hy)
    obtain ⟨ha,hb⟩ := hu z hz _ hcy he
    exact hp'.ne' (hs p (hc.back ha hx).2 ((cycles.mp hb).of_dvd (dvd_mul_left _ _)))
  obtain ⟨r,w,hr,h⟩ := extend hint hd free
  refine ⟨r,w,hr,fun i z hz => Nat.coprime_of_dvd fun p hp hp' hv => ?_⟩
  have hn : 0 < s.num z := Nat.succ_pos _
  have hq : s.term z ≠ 0 := by
    intro he
    exact hn.ne' (by rw [← Nat.mul_div_cancel' (hint z),show s.num z / s.b = 0 from he,mul_zero])
  exact h i p (mem_biUnion.mpr ⟨z,hz,Nat.mem_primeFactors.mpr ⟨hp,hv,hq⟩⟩) hp.one_lt hp'

end DecimalFixedPoint.Span
