import QuadSmall
import QuadNeed

/-! # Four mandatory prime residues cannot all occur in one decimal cycle of length four -/

namespace DecimalFixedPoint.Quads
open Tiles

variable {n W b p x : ℕ}

private def matches40 (L : List ℕ) (x : ℕ) : Bool := decide (x%40 ∈ L)

private def matches80 (x : ℕ) : Bool :=
  decide (x%80 ∈ high) || decide (x%1000%80 ∈ high)

private def test (W : ℕ) : Bool :=
  !(anyTurn (matches40 plusC) W && anyTurn (matches40 minusA) W &&
    anyTurn (matches40 minusB) W && anyTurn matches80 W)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem checked : (List.range 10000).all test := by decide +kernel

private theorem suffix {M : ℕ} (hm : M ∣ 10000) (ht : M ∣ shift p)
    (hd : shift p ∣ 9999*p+x) : p%M=x%M := by
  have hh := (Nat.modEq_zero_iff_dvd.mpr (ht.trans hd)).add_right p
  rw [show 9999*p+x+p=10000*p+x by ring,zero_add] at hh
  have he := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hm p)).add_right x
  rw [zero_add] at he
  exact hh.symm.trans he

private theorem read (P : ℕ → Bool) (hf : fits W p)
    (h : ∀ x, shift p ∣ 9999*p+x → P x) : anyTurn P W := by
  simp only [fits,anyTurn,Bool.or_eq_true,beq_iff_eq,←Nat.dvd_iff_mod_eq_zero] at hf
  simp only [anyTurn,Bool.or_eq_true]
  exact hf.imp (fun a => a.imp (fun b => b.imp (h _) (h _)) (h _)) (h _)

private theorem width (hl : 100≤p) : 1000 ∣ shift p := by
  have hh := (Nat.lt_digits_length_iff (b:=10) (k:=2) (by decide) p).mpr hl
  exact pow_dvd_pow 10 hh

private theorem read40 {L : List ℕ} (hf : fits W p) (hl : 100≤p) (hr : p%40 ∈ L) :
    anyTurn (matches40 L) W := by
  apply read _ hf
  intro x hd
  have he := suffix (by decide : 40 ∣ 10000) (dvd_trans (by decide) (width hl)) hd
  exact decide_eq_true (he ▸ hr)

private theorem read80 (hf : fits W p) (hl : 100≤p) (hr : p%80 ∈ high) :
    anyTurn matches80 W := by
  apply read _ hf
  intro x hd
  simp only [matches80,Bool.or_eq_true,decide_eq_true_eq]
  by_cases hh : 1000≤p
  · have ht := (Nat.lt_digits_length_iff (b:=10) (k:=3) (by decide) p).mpr hh
    have he := suffix (by decide : 80 ∣ 10000) (dvd_trans (by decide : 80 ∣ 10^4)
      (pow_dvd_pow 10 ht)) hd
    exact .inl (he ▸ hr)
  have he := suffix (by decide : 1000 ∣ 10000) (width hl) hd
  rw [Nat.mod_eq_of_lt (by omega)] at he
  exact .inr (he ▸ hr)

theorem impossible (h : Pattern n W b) : False := by
  obtain ⟨c,hc,hl,ho⟩ := h.part
  obtain ⟨R,T,U,s⟩ := split_sum ho hl
  have property {p : ℕ} (hp : p.Prime) (hd : p ∣ R*T*U) : fits W p ∧ 100≤p := by
    rw [←s.prod] at hd
    exact ⟨h.sub hc hp hd,h.large hc ho hp hd⟩
  obtain ⟨⟨u,hu,hd,hr⟩,⟨v,hv,he,hs⟩,⟨w,hw,hf,ht⟩,⟨z,hz,hg,hi⟩⟩ :=
    s.force (fun _ hp hd => (property hp hd).2)
  obtain ⟨h₁,h₂⟩ := property hu (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd T) U)
  obtain ⟨h₃,h₄⟩ := property hv (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left he T) U)
  obtain ⟨h₅,h₆⟩ := property hw (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hf R) U)
  obtain ⟨h₇,h₈⟩ := property hz (dvd_mul_of_dvd_right hg (R*T))
  have hx := List.all_eq_true.mp checked W (List.mem_range.mpr h.hw')
  simp [test,read80 h₁ h₂ hr,read40 h₃ h₄ hs,read40 h₅ h₆ ht,read40 h₇ h₈ hi] at hx

end DecimalFixedPoint.Quads
