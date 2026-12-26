import TinySolutions
import ClearDecode

/-! # Recover the actual progression from a signed binomial multiple -/

namespace DecimalFixedPoint.Tiny

open OeisA67599 Progression

variable {n b D L K X Y : ℕ}

theorem short_fraction (hn : 2 ≤ n) (ha : a n = n) (hL : 1 ≤ L)
    (hb : 0 < b) (hb' : b < 10^L) (hk : 0 < K) (hk' : K < 10^L)
    (hx : X < 10^L) (hy : Y < 10^L)
    (he : b*n+X = K*10^D+Y) (hs : Clear.threshold (few n 2) L ≤ D)
    (ht : b / Nat.gcd b (Y-X) < 10^6) :
    b+X < Y ∧ ∃ x ∈ rows, ∃ i, n = x.m * x.term i ∧ (x.term i).Prime ∧
      b / Nat.gcd b (Y-X) = x.m-10 ∧ Y-X = x.m * Nat.gcd b (Y-X) ∧
      (x.m = 2187 ∨ x.m = 2401 ∨ 50421 ≤ x.m) := by
  obtain ⟨hlt,m,q,rfl,hm,hq,hmax,h₁,h₂⟩ := Clear.decode hn ha hL hb hb' hk hk' hx hy he hs
  have hdiv : b / Nat.gcd b (Y-X) = m-10 := by
    exact Nat.div_eq_of_eq_mul_left (Nat.gcd_pos_of_pos_left _ hb) h₁
  rw [hdiv] at ht
  obtain ⟨x,hmem,rfl,i,hi,hp⟩ := (classified m q).mp ⟨hm,ht,hq,hmax,ha⟩
  refine ⟨hlt,x,hmem,i,by rw [hi],hp,hdiv,h₂,?_⟩
  obtain ⟨_,_,hA,hl,hu,hd,_,_,hf⟩ := exact_row hmem
  rw [←hA] at hl hu
  rcases small_first hm hl hu ((hf x.d).mpr (Nat.ModEq.refl _)) ht hd with h|h|⟨h,_⟩
  · exact .inl h
  · exact .inr (.inl h)
  exact .inr (.inr h)

theorem only_two (hn : 2 ≤ n) (ha : a n = n) (hL : 1 ≤ L)
    (hb : 0 < b) (hb' : b < 10^L) (hk : 0 < K) (hk' : K < 10^L)
    (hx : X < 10^L) (hy : Y < 10^L)
    (he : b*n+X = K*10^D+Y) (hs : Clear.threshold (few n 2) L ≤ D)
    (ht : b / Nat.gcd b (Y-X) < 50411) :
    b+X < Y ∧ (b / Nat.gcd b (Y-X) = 2177 ∨ b / Nat.gcd b (Y-X) = 2391) := by
  obtain ⟨h,x,_,_,_,_,hd,_,h₀⟩ := short_fraction hn ha hL hb hb' hk hk' hx hy he hs (by omega)
  exact ⟨h,by omega⟩

end DecimalFixedPoint.Tiny
