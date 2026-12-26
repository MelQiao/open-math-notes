import CycleFirst
import CycleSmall

/-! # The leading prime must be the repeated word itself -/

namespace DecimalFixedPoint.Triples
open OeisA67599 Tiles

variable {n W b p v x z S : ℕ}

theorem Pattern.front (h : Pattern n W b) (hz : 0<z) (hs : S<10^x)
    (he : n=z*10^x+S) : ∃ i, 999*z < W*10^i ∧ W*10^i ≤ 999*(z+1) := by
  have h₁ : 999*n+W=W*10^(3*b) := by
    have h₀ := series_eq 3 b
    rw [show 10^3-1=999 by decide] at h₀
    rw [← h₀,h.he]
    ring
  have hx := Nat.le_mul_of_pos_left (10^x) hz
  have h₂ := h.size.1
  have hl := (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp
    (show 10^x<10^(3*b) by omega)
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hl.le
  rw [he,hi,add_comm x,pow_add,← mul_assoc] at h₁
  have hw := h.hw
  have hw' := h.hw'
  have hx' : 0<10^x := by positivity
  refine ⟨i,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a:=10^x)
    rw [← h₁,mul_assoc]
    omega
  apply Nat.le_of_mul_le_mul_right _ hx'
  rw [← h₁,mul_assoc 999,add_mul z,one_mul]
  omega

private theorem place (h : Pattern n W b) (hp : p<1000)
    (hp' : 0<p) (hs : S<10^x) (he : n=p*10^x+S) :
    (p<10 ∧ W/100=p) ∨ (p<100 ∧ W/10=p) ∨ W=p := by
  obtain ⟨i,h₁,h₂⟩ := h.front hp' hs he
  have hw := h.hw
  have hw' := h.hw'
  have h₃ : i≤3 := by
    by_contra! ht
    have hh := Nat.mul_le_mul hw
      (Nat.pow_le_pow_right (by decide : 0<10) (show 4 ≤ i by omega))
    norm_num at hh
    omega
  interval_cases i <;> norm_num at h₁ h₂ <;> omega

private def clash (W : ℕ) : Bool :=
  let p := W/100
  let v := W/10%10
  if fits W 1 ∧ (p=2 ∨ p=3 ∨ p=5 ∨ p=7) ∧ 0<v ∧ p^v ∣ W ∧ ¬p^(v+1) ∣ W then
    [2,3,13,103,107,109].any fun r => decide (r ∣ W) && !fits W r
  else true

set_option maxRecDepth 8000 in
private theorem tested : (List.range 1000).all clash := by decide +kernel

private theorem small_factor (h : Pattern n W b) (hp : p ∈ n.primeFactors)
    (hl : p<100) (hv : n.factorization p=v) (hs : S<10^x)
    (he : n=(p*shift v+v)*10^x+S) : False := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hw := h.hw
  have hw' := h.hw'
  have hn := h.hn
  have hh : ¬p ∣ series 3 b := fun e =>
    (not_le_of_gt hl) (h.exclude hp' e (by omega)).1
  have hv' : W.factorization p=v := by
    rw [h.he,Nat.factorization_mul (by omega) (by
      have := h.he
      intro h₀
      rw [h₀,mul_zero] at this
      omega),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hh,add_zero] at hv
    exact hv
  have h₁ := exponent_pos hn hp
  have h₂ : p^v ∣ W := (hp'.pow_dvd_iff_le_factorization (by omega)).mpr hv'.ge
  have h₃ : ¬p^(v+1) ∣ W := by rw [hp'.pow_dvd_iff_le_factorization (by omega),hv'];omega
  have hp₂ := hp'.two_le
  have h₄ : v<10 := by
    by_contra! ht
    have h₅ := (Nat.pow_le_pow_left hp₂ 10).trans
      ((Nat.pow_le_pow_right hp'.pos ht).trans (Nat.le_of_dvd (by omega) h₂))
    omega
  rw [shift_digit (by omega) h₄] at he
  have hd : p ∣ W := (dvd_pow_self p (by omega : v≠0)).trans h₂
  have h₀ : W/10=p*10+v := by
    rcases place h (p:=p*10+v) (by omega) (by omega) hs he with e|e|e
    · omega
    · exact e.2
    have hdiv : p ∣ v := (Nat.dvd_add_iff_right (dvd_mul_right p 10)).mpr (e ▸ hd)
    have := Nat.le_of_dvd (by omega) hdiv
    omega
  have hu := h.unit
  have hc : W/100=p := by omega
  have ht : v=W/10%10 := by omega
  have h₅ : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
    have : p≤9 := by omega
    interval_cases p <;> first | omega | exact absurd hp' (by decide +kernel)
  have h₆ := List.all_eq_true.mp tested W (List.mem_range.mpr hw')
  simp only [clash,hc,← ht,if_pos (show fits W 1 ∧ (p=2 ∨ p=3 ∨ p=5 ∨ p=7) ∧
    0<v ∧ p^v ∣ W ∧ ¬p^(v+1) ∣ W from ⟨hu,h₅,by omega,h₂,h₃⟩)] at h₆
  obtain ⟨r,hr,hr'⟩ := List.any_eq_true.mp h₆
  have hpr : r.Prime := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hr'
  have hh := h.factor hpr (hr'.1.trans (by rw [h.he];exact dvd_mul_right _ _))
  simp [hh] at hr'

theorem Pattern.leading (h : Pattern n W b) :
    W.Prime ∧ (∀ z ∈ n.primeFactors, W≤z) ∧ (W%10=1 → W<200) := by
  obtain ⟨p,hp,hmin,hw,x,S,hS,he⟩ := h.head
  have h₁ := h.hn
  have h₂ := h.hw'
  have hv := exponent_pos h.hn hp
  have hl : 100 ≤ p := by
    by_contra! hl
    exact small_factor h hp hl rfl hS he
  have h' : n=p*10^((Nat.digits 10 (n.factorization p)).length+x)+
      (n.factorization p*10^x+S) := by
    exact he.trans (by rw [pow_add,add_mul,mul_assoc,shift,add_assoc])
  have hs : n.factorization p*10^x+S<10^((Nat.digits 10 (n.factorization p)).length+x) := by
    have ht := Nat.mul_le_mul_right (10^x) (lt_shift (n.factorization p))
    rw [Nat.succ_mul,shift] at ht
    rw [pow_add]
    omega
  have hh : W=p := by
    rcases place h (by omega) (by omega) hs h' with hh|hh|hh <;> omega
  subst p
  have hw' := Nat.prime_of_mem_primeFactors hp
  refine ⟨hw',hmin,fun hend => ?_⟩
  have hd : ¬W ∣ series 3 b := fun e => (h.exclude hw' e h₂).2.2 hend
  have ht : n.factorization W=1 := by
    have hz : series 3 b≠0 := by
      have h₀ := h.he
      intro h'
      rw [h',mul_zero] at h₀
      omega
    rw [h.he,Nat.factorization_mul hw'.ne_zero hz,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hd,add_zero,hw'.factorization_self]
  rw [ht,shift_digit (by decide) (by decide)] at he
  obtain ⟨i,h₃,h₄⟩ := h.front (by omega) hS he
  have hi : 4 ≤ i := by
    by_contra! hh
    have := Nat.mul_le_mul_left W
      (Nat.pow_le_pow_right (by decide : 0<10) (show i≤3 by omega))
    norm_num at this
    omega
  have := Nat.mul_le_mul_left W (Nat.pow_le_pow_right (by decide : 0<10) hi)
  norm_num at this
  omega

end DecimalFixedPoint.Triples
