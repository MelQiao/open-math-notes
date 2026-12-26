import WordRadical
import SparseContent
import Mathlib.Tactic.NormNum.Prime

/-! # The two basic denominators cannot support two long prime blocks -/

namespace DecimalFixedPoint.Barcode

open OeisA67599 Polynomial

variable {B M p q δ : ℕ}

private theorem cube_list (hp : p.Prime) (hx : δ ∣ p^2) :
    δ = 1 ∨ δ = p ∨ δ = p^2 := by
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hx
  interval_cases i <;> simp

private theorem split (hp : p.Prime) (hq : q.Prime) (hd : δ ∣ (p*q)^2) :
    δ ∈ [1, p, p^2, q, p*q, p^2*q, q^2, p*q^2, p^2*q^2] := by
  rw [mul_pow] at hd
  obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hd
  rcases cube_list hp hu with rfl | rfl | rfl <;>
    rcases cube_list hq hv with rfl | rfl | rfl <;> simp

/-- K has a squarefree part after removing a factor ≤ 729. -/
private def small (K : ℕ) := ∃ U V : ℕ, K = U*V ∧ Squarefree U ∧ 0 < V ∧ V ≤ 729

private theorem atom (p : ℕ) (hp : p.Prime) : Squarefree p :=
  (Nat.prime_iff.mp hp).squarefree

private theorem more {u v : ℕ} (hs : Squarefree u) (ht : Squarefree v)
    (hc : u.Coprime v) : Squarefree (u*v) :=
  (Nat.squarefree_mul hc).mpr ⟨hs,ht⟩

local macro "factors" : tactic =>
  `(tactic| repeat' first | apply more | apply atom | norm_num)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem certificate (hb : B = 2177 ∨ B = 2391) (hd : δ ∣ B^2) :
    small (10*B+δ) := by
  rcases hb with rfl | rfl
  · have h := split (p:=7) (q:=311) (by norm_num) (by norm_num) hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨3*41*59,3,by decide,by factors,by decide⟩
    · exact ⟨3*7*17*61,1,by decide,by factors,by decide⟩
    · exact ⟨3*7*1039,1,by decide,by factors,by decide⟩
    · exact ⟨71*311,1,by decide,by factors,by decide⟩
    · exact ⟨7*11*311,1,by decide,by factors,by decide⟩
    · exact ⟨7*17*311,1,by decide,by factors,by decide⟩
    · exact ⟨3*127*311,1,by decide,by factors,by decide⟩
    · exact ⟨3*7*107*311,1,by decide,by factors,by decide⟩
    · exact ⟨3*7*311,729,by decide,by factors,by decide⟩
  · have h := split (p:=3) (q:=797) (by norm_num) (by norm_num) hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨23911,1,by decide,by factors,by decide⟩
    · exact ⟨3*2657,3,by decide,by factors,by decide⟩
    · exact ⟨3*7*17*67,1,by decide,by factors,by decide⟩
    · exact ⟨31*797,1,by decide,by factors,by decide⟩
    · exact ⟨3*11*797,1,by decide,by factors,by decide⟩
    · exact ⟨3*13*797,1,by decide,by factors,by decide⟩
    · exact ⟨797*827,1,by decide,by factors,by decide⟩
    · exact ⟨3*269*797,3,by decide,by factors,by decide⟩
    · exact ⟨3*7*797,343,by decide,by factors,by decide⟩

theorem no_two {J x : ℕ} {P G T : ℤ[X]}
    (hb : B = 2177 ∨ B = 2391) (hm : 2 ≤ M) (hs : 100 * a M < M)
    (hc : B.Coprime q) (hx : 0 < x)
    (hp : P.eval 0 = ↑(M*J)) (hg : G.eval 0 = ↑x)
    (h1 : G.eval 1 = ↑(B*q)) (ht : T.eval 0 = ↑(10*x+B))
    (he : P * G = C (B:ℤ) * T) : False := by
  obtain ⟨d,hd,heq⟩ := prefix_dvd (k:=0) (by omega : 0 < B) hc hx hp hg h1 ht
    (by simpa using he)
  rw [pow_zero,one_mul] at heq
  obtain ⟨U,V,huv,hu,hv,hb'⟩ := certificate hb (δ:=d) ⟨x,hd.symm⟩
  have h := excess hm hu hv (show M ∣ U*V from ⟨J,huv.symm.trans heq.symm⟩) hs
  have ht' : 10 ≤ 10^M.primeFactors.card :=
    Nat.le_self_pow (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hm)).ne' _
  omega

end DecimalFixedPoint.Barcode
