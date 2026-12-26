import LocalRay

/-! # Tests at 2 and 5 on a possible root of the length polynomial -/

namespace DecimalFixedPoint.Affine

variable {p m M A d h u w i j x y k : ℕ}

private theorem odd_reduction (hp : Axes p m) (hg : Good M) (ha : ¬p ∣ A)
    (hM : 0<M) (hA : 0<A) (hu : 0<u) (hw : 0<w) (ho : d%2=1)
    (hh : 0<h) (hb : Rescaled M A d h u w) :
    ∃ k x y, 0<k ∧ h=(d+1)*k ∧ ¬p ∣ x ∧ ¬p ∣ y ∧
      p^k ∣ A*y^(d+1)+x^(d+1) := by
  obtain ⟨k,x,y,hk,he,hx,hy,hs⟩ := rescale hp hg ha hM hA hu hw hh hb
  rcases hs with ⟨h₀,_⟩ | ⟨_,hs⟩
  · omega
  have hp' : p=2 ∨ p=5 := by rcases hp with h'|h' <;> omega
  have hc := (hp.prime.1.coprime_iff_not_dvd.mpr (hg.one hp')).pow_left k
  refine ⟨k,x,y,hk,he,hx,hy,hc.dvd_of_dvd_mul_left ?_⟩
  rw [mul_add,← mul_assoc,hs,← hp.prod,mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_right _ _) _) _) _

private theorem four_five (hx : ¬5 ∣ x) : x^4 ≡ 1 [MOD 5] := by
  have h : x%5=1 ∨ x%5=2 ∨ x%5=3 ∨ x%5=4 := by omega
  unfold Nat.ModEq
  rw [Nat.pow_mod]
  rcases h with h|h|h|h <;> rw [h]

private theorem two_eight (hx : ¬2 ∣ x) : x^2 ≡ 1 [MOD 8] := by
  have h : x%8=1 ∨ x%8=3 ∨ x%8=5 ∨ x%8=7 := by omega
  unfold Nat.ModEq
  rw [Nat.pow_mod]
  rcases h with h|h|h|h <;> rw [h]

private theorem pow_multiple {t e m : ℕ} (hx : x^t ≡ 1 [MOD m]) (ht : t ∣ e) :
    x^e ≡ 1 [MOD m] := by
  obtain ⟨f,rfl⟩ := ht
  rw [pow_mul]
  simpa only [one_pow] using hx.pow f

private theorem sum_mod {e n : ℕ} (hd : n ∣ A*y^e+x^e)
    (hx : x^e ≡ 1 [MOD n]) (hy : y^e ≡ 1 [MOD n]) : n ∣ A+1 := by
  have h := (hy.mul_left A).add hx
  rw [mul_one] at h
  exact (h.dvd_iff (dvd_refl _)).mp hd

private theorem squares (hx : ¬5 ∣ x) (hy : ¬5 ∣ y) (hd : 5 ∣ A*y^2+x^2) :
    A%5=1 ∨ A%5=4 := by
  have sq {z : ℕ} (hz : ¬5 ∣ z) : z^2%5=1 ∨ z^2%5=4 := by
    rw [Nat.pow_mod]
    have h : z%5=1 ∨ z%5=2 ∨ z%5=3 ∨ z%5=4 := by omega
    rcases h with h|h|h|h <;> rw [h] <;> decide
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod] at hd
  rcases sq hy with h|h <;> rw [h] at hd <;> rcases sq hx with h'|h' <;> omega

/-- The possible local behaviour when h>0. -/
def Possible (A d h : ℕ) : Prop :=
  (¬10 ∣ A → d+1 ∣ h) ∧
  (¬5 ∣ A → d%2=1 → (A%5=1 ∨ A%5=4) ∧ (d%4=3 → A%5=4)) ∧
  (¬2 ∣ A → d%2=1 → 2^(min 3 (h/(d+1))) ∣ A+1)

theorem possible_of_rescaled (hg : Good M)
    (hM : 0<M) (hA : 0<A) (hu : 0<u) (hw : 0<w)
    (hh : 0<h) (hb : Rescaled M A d h u w) : Possible A d h := by
  refine ⟨?_,?_,?_⟩
  · intro ht
    by_cases h2 : 2 ∣ A
    · have h5 : ¬5 ∣ A := by omega
      obtain ⟨k,_,_,_,he,_⟩ := rescale (p:=5) (m:=2) (.inr ⟨rfl,rfl⟩) hg h5 hM hA hu hw hh hb
      exact ⟨k,he⟩
    obtain ⟨k,_,_,_,he,_⟩ := rescale (p:=2) (m:=5) (.inl ⟨rfl,rfl⟩) hg h2 hM hA hu hw hh hb
    exact ⟨k,he⟩
  · intro h5 ho
    obtain ⟨k,x,y,hk,_,hx,hy,hs⟩ := odd_reduction (p:=5) (m:=2) (.inr ⟨rfl,rfl⟩)
      hg h5 hM hA hu hw ho hh hb
    have hd := dvd_trans (dvd_pow (dvd_refl 5) hk.ne') hs
    constructor
    · obtain ⟨b,hb⟩ : 2 ∣ d+1 := by omega
      rw [hb,mul_comm 2 b,pow_mul,pow_mul] at hd
      have hp : Nat.Prime 5 := by decide
      exact squares (fun h => hx (hp.dvd_of_dvd_pow h)) (fun h => hy (hp.dvd_of_dvd_pow h)) hd
    · intro he
      have := sum_mod hd (pow_multiple (four_five hx) (by omega))
        (pow_multiple (four_five hy) (by omega))
      omega
  · intro h2 ho
    obtain ⟨k,x,y,_,he,hx,hy,hs⟩ := odd_reduction (p:=2) (m:=5) (.inl ⟨rfl,rfl⟩)
      hg h2 hM hA hu hw ho hh hb
    rw [he,Nat.mul_div_cancel_left _ (by omega)]
    have hmod : 2^min 3 k ∣ 8 := pow_dvd_pow _ (min_le_left _ _)
    have hdiv := dvd_trans (pow_dvd_pow 2 (min_le_right 3 k)) hs
    exact sum_mod hdiv ((pow_multiple (two_eight hx) (by omega : 2 ∣ d+1)).of_dvd hmod)
      ((pow_multiple (two_eight hy) (by omega : 2 ∣ d+1)).of_dvd hmod)

end DecimalFixedPoint.Affine

