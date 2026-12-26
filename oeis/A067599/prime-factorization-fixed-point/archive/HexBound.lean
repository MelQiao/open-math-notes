import HexCount
import SparseMatrix
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-! # An effective common-divisor bound for three terms -/

namespace DecimalFixedPoint.Sparse

open Finset

variable {p h L R K f J : ℕ} {v w : Point} {c x : Fin 3 → ℕ}

/-- Record exponents relative to the exponent of the exceptional coefficient. -/
def spot (x : Fin 3 → ℕ) (h : ℕ) (v : Point) (i : Fin 3) :=
  (v.1*x i+v.2 i+(h-v.2 0))%h

private theorem difference (hs : w.1≤v.1) (i : Fin 3) (hv : v.2 0<h) (hw : w.2 0<h)
    (ha : w.2 i+v.2 0<h) (he : spot x h v i=spot x h w i) :
    ∃ t, (v.1-w.1)*x i+v.2 i+w.2 0=w.2 i+v.2 0+t*h := by
  have hm : v.1*x i+v.2 i+(h-v.2 0) ≡ w.1*x i+w.2 i+(h-w.2 0) [MOD h] := he
  have hn : (v.1-w.1)*x i+v.2 i+w.2 0 ≡ w.2 i+v.2 0 [MOD h] := by
    apply Nat.ModEq.add_left_cancel' (w.1*x i+h)
    have hl := Nat.mul_le_mul_right (x i) hs
    rw [Nat.sub_mul]
    convert hm.add_right (v.2 0+w.2 0) using 1 <;> omega
  have hh := Nat.mod_le ((v.1-w.1)*x i+v.2 i+w.2 0) h
  rw [show _ % h = (w.2 i+v.2 0)%h from hn,Nat.mod_eq_of_lt ha] at hh
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hh).mp hn.symm
  exact ⟨t,by rw [mul_comm t];omega⟩

private theorem cone_inj (hf : f ∣ 10^h-1) (hj : 10^J ≤ f)
    (hc : f ∣ ∑ i,c i*10^(x i)) (hl : ∑ i,c i < 10^L)
    (hp : p.Prime) (hp' : ¬p ∣ 10) (hn : ¬p ∣ c 0) (hz : ∀ i, i≠0 → p ∣ c i)
    (hx : x 0=0) (hJ : R+2*L*K=J) (hh : J<h)
    (hv : v ∈ cone L R K) (hw : w ∈ cone L R K)
    (h₁ : spot x h v 1=spot x h w 1) (h₂ : spot x h v 2=spot x h w 2)
    (hs : w.1≤v.1) : v=w := by
  obtain ⟨hv',i₀,he₀⟩ := hex_spec (mem_sigma.mp hv).2
  obtain ⟨hw',i₁,he₁⟩ := hex_spec (mem_sigma.mp hw).2
  have hle := cone_width hv hw hs
  have hvi := hv' 0
  have hwi := hw' 0
  have he (i : Fin 3) : spot x h v i=spot x h w i := by
    fin_cases i
    · change spot x h v 0=spot x h w 0
      simp only [spot,hx,mul_zero,zero_add,Nat.add_sub_of_le (by omega : v.2 0≤h),
        Nat.add_sub_of_le (by omega : w.2 0≤h)]
    · exact h₁
    · exact h₂
  have hd (i : Fin 3) : ∃ t, (v.1-w.1)*x i+v.2 i+w.2 0=w.2 i+v.2 0+t*h :=
    difference hs i (by omega) (by omega) (by have := hw' i;omega) (he i)
  choose t ht using hd
  have ht₀ : t 0=0 := by
    have he := ht 0
    rw [hx,mul_zero] at he
    exact (Nat.mul_eq_zero.mp (show t 0*h=0 by omega)).resolve_right (by omega)
  by_cases hd' : 0 < v.1-w.1
  · have spread (i j : Fin 3) :
        (v.1-w.1)*x i+t j*h ≤ (v.1-w.1)*x j+t i*h+
          (radius L R K v.1+radius L R K w.1) := by
      have := ht i
      have := ht j
      have := hv' j
      have := hw' i
      omega
    have := rotation_bound hd' hf (by omega) hc hp hp' 0 ht₀ hn hz spread hl hj
    omega
  have hd₀ : v.1=w.1 := by omega
  have eq (i : Fin 3) : v.2 i+w.2 0=w.2 i+v.2 0 := by
    have ht' := ht i
    rw [hd₀,Nat.sub_self,zero_mul,zero_add] at ht'
    have hv'' := hv' i
    by_cases hti : t i=0
    · rwa [hti,zero_mul,add_zero] at ht'
    have hh' := Nat.le_mul_of_pos_left h (Nat.pos_of_ne_zero hti)
    omega
  have ha := eq i₀
  have hb := eq i₁
  have hvw : v.2=w.2 := by
    ext i
    have := eq i
    omega
  exact Sigma.ext hd₀ (heq_of_eq hvw)

theorem three_terms (hf : f ∣ 10^h-1) (hj : 10^J ≤ f)
    (hc : f ∣ ∑ i,c i*10^(x i)) (hl : ∑ i,c i < 10^L)
    (hp : p.Prime) (hp' : ¬p ∣ 10) (hn : ¬p ∣ c 0) (hz : ∀ i, i≠0 → p ∣ c i)
    (hx : x 0=0) (hh : 0<h) : J^3 ≤ 4*L*h^2 := by
  have hi : J<h := by
    have ht := Nat.one_lt_pow hh.ne' (by decide : 1<10)
    have hm := Nat.le_of_dvd (show 0<10^h-1 by omega) hf
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp (by omega)
  have hL : 0<L := by
    have hz := Finset.single_le_sum (s:=Finset.univ) (f:=c) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ 0)
    have hc₀ : c 0≠0 := fun h => hn (h.symm ▸ dvd_zero p)
    by_contra! h
    rw [show L=0 by omega,pow_zero] at hl
    omega
  let K := J/(2*L)
  let R := J%(2*L)
  have hJ : R+2*L*K=J := Nat.mod_add_div _ _
  have hr : R<2*L := Nat.mod_lt _ (by omega)
  let project := fun v : Point => (spot x h v 1,spot x h v 2)
  have hcard : (cone L R K).card ≤ ((range h) ×ˢ (range h)).card := by
    apply Finset.card_le_card_of_injOn project
    · intro v _
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hh),mem_range.mpr (Nat.mod_lt _ hh)⟩
    intro v hv w hw he
    have h₁ : spot x h v 1=spot x h w 1 := congrArg Prod.fst he
    have h₂ : spot x h v 2=spot x h w 2 := congrArg Prod.snd he
    rcases le_total w.1 v.1 with hs|hs
    · exact cone_inj hf hj hc hl hp hp' hn hz hx hJ hi hv hw h₁ h₂ hs
    exact (cone_inj hf hj hc hl hp hp' hn hz hx hJ hi hw hv h₁.symm h₂.symm hs).symm
  rw [card_product,card_range] at hcard
  have he := cone_large hr K
  rw [hJ] at he
  rw [pow_two]
  exact he.trans (Nat.mul_le_mul_left _ hcard)

end DecimalFixedPoint.Sparse
