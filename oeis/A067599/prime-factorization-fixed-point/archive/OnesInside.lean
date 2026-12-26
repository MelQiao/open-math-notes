import TileOnes
import OnesSpan

/-! # Prime blocks inside the periodic digits of a repunit cofactor -/

namespace DecimalFixedPoint.Ones

open OeisA67599 Progression Tiles

variable {m p H t K x l M S i : ℕ}

theorem shrink (hk : K<10^l) (ht : 0<t) (he : 90*a m+(K+9)=K*10^t) :
    ∃ H, 0<H ∧ H≤10^l ∧ H ≡ K [MOD 9] ∧ 9*a m+H=K*10^(t-1) := by
  rw [← Nat.sub_add_cancel ht,pow_succ] at he
  have h : 10 ∣ K+9 := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (by decide : 10 ∣ 90) (a m))).mpr
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  obtain ⟨H,hH⟩ := h
  refine ⟨H,by omega,by omega,?_,?_⟩
  · unfold Nat.ModEq
    omega
  rw [← mul_assoc] at he
  change 90*a m+(K+9)=K*10^(t-1)*10 at he
  omega

theorem inner_prime (hh : 0<H) (hh' : H≤10^l) (he : 9*a m+H=K*10^(t-1))
    (hS : S<10^x) (hA : a m=(M*shift p+p)*10^x+S) (hp : p.Prime)
    (h₁ : l≤x) (h₂ : (Nat.digits 10 p).length+x≤t-1) :
    (H%9=1 ∧ p=series 1 (Nat.digits 10 p).length) ∨
      (H%9≠1 ∧ p≤9 ∧ p%9=H%9) := by
  have hd : shift p*10^x ∣ 9*a m+H := by
    rw [shift,← pow_add,he]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ h₂) _
  obtain ⟨b,c,hb,hc,_,hc',hbc⟩ := extract (E:=0) hA hS hh (by simpa using hd)
  rw [add_zero] at hbc
  have hcx : c≤9 := by
    have h' := hh'.trans (Nat.pow_le_pow_right (by decide : 0<10) h₁)
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a:=10^x)
    omega
  have hb' : b≤9 := by
    apply Nat.le_of_mul_le_mul_right _ (shift_pos p)
    have := lt_shift p
    omega
  have hh₀ : c ≡ H [MOD 9] := by
    have h : c*10^x ≡ c [MOD 9] := by simpa using (ninth x).mul_left c
    rw [hc'] at h
    exact h.symm.trans Nat.ModEq.modulus_mul_add
  have hu : b=c := by
    have h : b*shift p ≡ b [MOD 9] := by
      simpa [shift] using (ninth (Nat.digits 10 p).length).mul_left b
    rw [← hbc] at h
    have he₀ : b ≡ c [MOD 9] := h.symm.trans Nat.ModEq.modulus_mul_add
    unfold Nat.ModEq at he₀
    omega
  subst b
  have hpp : p=c*series 1 (Nat.digits 10 p).length := by
    rw [shift,← nines, mul_add,mul_one] at hbc
    nlinarith only [hbc]
  have hd' : c ∣ p := ⟨_,hpp⟩
  unfold Nat.ModEq at hh₀
  rcases hp.eq_one_or_self_of_dvd _ hd' with h|h
  · rw [h,one_mul] at hpp
    exact .inl ⟨by omega,hpp⟩
  have hp₂ := hp.two_le
  exact .inr ⟨by omega,by omega,by omega⟩

theorem repunit_short (hp : p.Prime) (hrep : p=series 1 i)
    (hd : p ∣ K*10^t+1) (hk : K<10^l) : i≤l+1 := by
  have hi := index_prime (hrep ▸ hp)
  let w := (i-t%i)%i
  have hw : w < i := Nat.mod_lt _ hi.pos
  have h₁ : i ∣ t+w := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod, Nat.mod_mod,Nat.add_mod_mod,
      Nat.add_sub_of_le (Nat.mod_lt t hi.pos).le,Nat.mod_self]
  have h₂ : p ∣ series 1 (t+w) := hrep ▸ series_dvd h₁
  have h₃ : 10^t*10^w ≡ 1 [MOD p] := by
    rw [← pow_add,← nines]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h₂ 9)).add_right 1
  have h₄ : p ∣ K+10^w := by
    have h := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd (10^w))
    rw [add_mul,one_mul,mul_assoc] at h
    have h' := (h₃.mul_left K).add_right (10^w)
    rw [mul_one] at h'
    exact Nat.modEq_zero_iff_dvd.mp (h'.symm.trans h)
  by_contra! h
  have hs := Nat.le_of_dvd (by positivity) h₄
  have h₅ := Nat.pow_le_pow_right (by decide : 0<10) (show l ≤ i-2 by omega)
  have h₆ := Nat.pow_le_pow_right (by decide : 0<10) (show w ≤ i-2+1 by omega)
  have h₇ : 9*p+1=10^(i-2+1+1) := by
    rw [show i-2+1+1=i by omega,hrep,nines]
  rw [pow_succ,pow_succ] at h₇
  rw [pow_succ] at h₆
  omega

end DecimalFixedPoint.Ones
