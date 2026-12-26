import TileSeries

/-! # What a two-digit repeated word forces at a prime occurrence -/

namespace DecimalFixedPoint.Tiles

open OeisA67599

variable {n W x b p c : ℕ}

theorem repeated_lt {f : ℕ} (hw : W<10^f) (b : ℕ) :
    W*series f b < 10^(f*b) := by
  have h := Nat.mul_le_mul_right (series f b) (show W≤10^f-1 by omega)
  have := series_eq f b
  omega

theorem digit_one (hn : 2 ≤ n) (ha : a n=n) (hm : Entry n 1)
    (hw : 0<W) (hw' : W<10) (hn' : n=W*series 1 b) : W=1 := by
  have hh : 10^(1*b) ∣ 9*n+W := by
    refine ⟨W,?_⟩
    rw [one_mul,hn',← nines b]
    ring
  obtain ⟨c,y,_,hc,he,hd⟩ := read_entry hn ha (by decide) hm
    (show n<10^(1*b) by rw [hn']; exact repeated_lt hw' b) hw (by omega) hh
  rw [shift_digit (by decide) (by decide)] at hd
  have he' : c ≡ W [MOD 9] :=
    (by simpa using (ninth y).mul_left c : c*10^y ≡ c [MOD 9]).symm.trans he
  unfold Nat.ModEq at he'
  omega

private theorem parity (y : ℕ) : 10^y ≡ 1 [MOD 99] ∨ 10^y ≡ 10 [MOD 99] := by
  induction y with
  | zero => exact .inl (Nat.ModEq.refl _)
  | succ y ih =>
    rw [pow_succ]
    rcases ih with h|h
    · exact .inr (by simpa using h.mul_right 10)
    exact .inl ((h.mul_right 10).trans (by decide))

private theorem rotated {y : ℕ} (h : c*10^y ≡ W [MOD 99]) :
    c ≡ W [MOD 99] ∨ c*10 ≡ W [MOD 99] := by
  rcases parity y with he|he
  · exact .inl ((by simpa using he.mul_left c : c*10^y ≡ c [MOD 99]).symm.trans h)
  exact .inr ((he.mul_left c).symm.trans h)

theorem word_entry (hn : 2 ≤ n) (ha : a n=n)
    (hw : 10≤W) (hw' : W<100) (hn' : n=W*series 2 b)
    (hp : Entry n p) (hp' : 0<p) :
    ∃ c, 0<c ∧ c≤99 ∧ (c ≡ W [MOD 99] ∨ c*10 ≡ W [MOD 99]) ∧ shift p ∣ 99*p+c := by
  have hh : 10^(2*b) ∣ 99*n+W := by
    refine ⟨W,?_⟩
    have he : 99*series 2 b+1=10^(2*b) := series_eq 2 b
    rw [hn',← he]
    ring
  obtain ⟨c,y,hc,hc',he,hd⟩ := read_entry hn ha hp' hp
    (show n<10^(2*b) by rw [hn']; exact repeated_lt hw' b) (by omega) (by omega) hh
  exact ⟨c,hc,hc',rotated he,hd⟩

theorem form (hn : 2 ≤ n) (ha : a n=n) (hm : Entry n 1)
    (hw : 10≤W) (hw' : W<100) (hn' : n=W*series 2 b) :
    ∃ x, x<10 ∧ (W=10+x ∨ W=10*x+1) := by
  obtain ⟨c,hc,hc',he,hd⟩ := word_entry hn ha hw hw' hn' hm (by decide)
  rw [shift_digit (by decide) (by decide)] at hd
  unfold Nat.ModEq at he
  refine ⟨c/10,by omega,?_⟩
  omega

def Compatible (x p : ℕ) : Prop :=
  shift p ∣ 99*p+(10+x) ∨ shift p ∣ 99*p+(10*x+1)

theorem matches_word (hn : 2 ≤ n) (ha : a n=n)
    (hw : 10≤W) (hw' : W<100) (hn' : n=W*series 2 b)
    (hx : x<10) (he : W=10+x ∨ W=10*x+1)
    (hp : p.Prime) (hd : p ∣ n) : Compatible x p := by
  obtain ⟨c,hc,hc',he',hd'⟩ := word_entry hn ha hw hw' hn'
    (prime_entry (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)) hp.pos
  unfold Nat.ModEq at he'
  have hv : c=10+x ∨ c=10*x+1 := by omega
  rcases hv with rfl|rfl
  · exact .inl hd'
  exact .inr hd'

def Valid (x : ℕ) := x=3 ∨ x=4 ∨ x=6 ∨ x=7 ∨ x=9

theorem remaining (h : ∀ p : ℕ, p.Prime → p ∣ W → Compatible x p)
    (hw : 10≤W) (hx : x<10) (he : W=10+x ∨ W=10*x+1) (h1 : x≠1) :
    Valid x := by
  have h₂ : 2 ∣ W → Compatible x 2 := h 2 (by decide)
  have h₃ : 3 ∣ W → Compatible x 3 := h 3 (by decide)
  unfold Compatible at h₂ h₃
  rw [shift_digit (by decide) (by decide)] at h₂ h₃
  unfold Valid
  omega

theorem period_test (hx : Valid x)
    (h : ∀ p : ℕ, p.Prime → p ∣ series 2 b → Compatible x p) :
    Nat.Coprime b 30 := by
  have h₂ : ¬2 ∣ b := by
    intro hd
    have hf := h 101 (by decide +kernel) (dvd_trans (by decide : 101 ∣ series 2 2)
      (subseries (by decide) hd))
    unfold Compatible at hf
    unfold Valid at hx
    rw [show shift 101=1000 by decide] at hf
    omega
  have h₃ : ¬3 ∣ b := by
    intro hd
    have hf := h 3 (by decide) (dvd_trans (by decide : 3 ∣ series 2 3)
      (subseries (by decide) hd))
    have hg := h 7 (by decide) (dvd_trans (by decide : 7 ∣ series 2 3)
      (subseries (by decide) hd))
    unfold Compatible at hf hg
    rw [shift_digit (by decide) (by decide)] at hf hg
    unfold Valid at hx
    omega
  have h₅ : ¬5 ∣ b := by
    intro hd
    have hf := h 271 (by decide +kernel) (dvd_trans (by decide : 271 ∣ series 2 5)
      (subseries (by decide) hd))
    unfold Compatible at hf
    rw [show shift 271=1000 by decide] at hf
    unfold Valid at hx
    omega
  rw [show 30=2*3*5 by decide,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
  exact ⟨⟨((show Nat.Prime 2 by decide).coprime_iff_not_dvd.mpr h₂).symm,
    ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h₃).symm⟩,
    ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h₅).symm⟩

end DecimalFixedPoint.Tiles
