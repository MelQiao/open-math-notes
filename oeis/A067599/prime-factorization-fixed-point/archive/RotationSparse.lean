import TilePair

/-! # A rotation proportional to a single power of ten -/

namespace DecimalFixedPoint.Tiles
open OeisA67599

variable {p n b W g f V z c x j : ℕ}

private theorem period (hg : 0 < g) : 10^g ≡ 1 [MOD 10^g-1] := by
  have hh := (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (10^g-1))).add_right 1
  rwa [Nat.sub_add_cancel (by have := Nat.one_lt_pow hg.ne' (by decide : 1<10);omega),zero_add] at hh

private theorem reduce (hg : 0 < g) (x : ℕ) : 10^x ≡ 10^(x%g) [MOD 10^g-1] := by
  have h := (period hg).pow (x/g)
  rw [←pow_mul,one_pow] at h
  simpa only [←pow_add,Nat.mod_add_div,mul_one] using h.mul_left (10^(x%g))

private theorem small (hj : j < g) : 10^j < 10^g-1 := by
  have h := Nat.pow_le_pow_right (by decide : 0<10) hj
  rw [pow_succ] at h
  have := Nat.one_le_pow j 10 (by decide)
  omega

private theorem unique {y : ℕ} (hz : z≤V) (hy : 0<y) (hy' : y<V)
    (he : z ≡ y [MOD V]) : z=y := by
  rcases eq_or_lt_of_le hz with h|h
  · unfold Nat.ModEq at he
    rw [h,Nat.mod_self,Nat.mod_eq_of_lt hy'] at he
    omega
  exact he.eq_of_lt_of_lt h hy'

private theorem no_two (hg : 0 < g) (hz : z≤10^g-1)
    (ht : z*10^x ≡ 10^j [MOD 10^g-1]) (hd : 10 ∣ (10^g-1)*2+z) : False := by
  let y := (g-1)*x
  have he : x+y=g*x := by
    dsimp [y]
    rw [Nat.sub_mul,one_mul,Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ hg)]
  have hh := (period hg).pow x
  rw [one_pow,←pow_mul,←he] at hh
  have ha := ht.mul_right (10^y)
  rw [mul_assoc,←pow_add,←pow_add] at ha
  have hk := hh.mul_left z
  rw [mul_one] at hk
  have hm := (hk.symm.trans ha).trans (reduce hg _)
  have hn := unique hz (by positivity) (small (Nat.mod_lt _ hg)) hm
  rw [hn] at hd
  have h₁ := Nat.one_le_pow g 10 (by decide)
  have hd₁ : 10 ∣ 10^g := by simpa only [pow_one] using pow_dvd_pow 10 hg
  rcases Nat.eq_zero_or_pos ((j+y)%g) with hj|hj
  · rw [hj,pow_zero] at hd
    omega
  have hd₂ : 10 ∣ 10^((j+y)%g) := by simpa only [pow_one] using pow_dvd_pow 10 hj
  omega

theorem no_sparse_turn (hn : 2≤n) (ha : a n=n) (h₀ : ∀ i : ℕ, 9*n+1 ≠ 10^i)
    (hf : 0 < f) (hg : 0 < g)
    (hw : 10^(f-1)≤W) (hw' : W<10^f) (he : n=W*series f b) (hc : 0 < c)
    (hD : c*(10^g-1)=10^f-1) (ht : c*10^x ≡ W [MOD 10^f-1]) : False := by
  have hc₁ := (reduce hg x).mul_left' c
  rw [hD] at hc₁
  have hj := Nat.mod_lt x hg
  have hl := Nat.mul_lt_mul_of_pos_left (small hj) hc
  rw [hD] at hl
  have hh := unique (show W≤10^f-1 by omega) (by positivity) hl (ht.symm.trans hc₁)
  have h : (10^g-1)*n+10^(x%g)=10^(f*b+x%g) := by
    rw [he,hh,pow_add,←series_eq f b,←hD]
    ring
  by_cases hj' : x%g=0
  · rw [hj',pow_zero,mul_one] at hh
    have hg₁ : g=1 := by
      by_contra! hh₁
      have ht₁ := Nat.pow_le_pow_right (by decide : 0<10) (show 2≤g by omega)
      have hx := Nat.mul_le_mul_left c (show 10≤10^g-1 by omega)
      have hy := Nat.mul_le_mul_right 10 hw
      rw [←pow_succ,Nat.sub_add_cancel hf] at hy
      omega
    rw [hj',hg₁,pow_zero,add_zero] at h
    exact h₀ (f*b) h
  have h₂ : 2 ∣ n := by
    rw [he,hh]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    exact (by decide : 2 ∣ 10).trans (dvd_pow_self _ hj')
  have hD₁ : 1≤10^g-1 := (Nat.one_le_pow (x%g) 10 (by decide)).trans (small hj).le
  have hn' : n<10^(f*b+x%g) := by
    have hu := Nat.mul_le_mul_right n hD₁
    rw [one_mul] at hu
    have := Nat.one_le_pow (x%g) 10 (by decide)
    omega
  obtain ⟨z,k,_,hz,ht,hd⟩ := read_entry hn ha (by decide : 0<2)
    (prime_entry (Nat.mem_primeFactors.mpr ⟨by decide,h₂,by omega⟩))
    hn' (by positivity) (small hj).le (dvd_of_eq h.symm)
  rw [shift_digit (by decide) (by decide)] at hd
  exact no_two hg hz ht hd

end DecimalFixedPoint.Tiles
