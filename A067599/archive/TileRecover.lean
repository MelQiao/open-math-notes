import PeriodLift

/-! # Recover the cofactor from the repeated word alone, given a large final prime -/

namespace DecimalFixedPoint.Tiles

open OeisA67599 Progression

variable {M q V W S U P B T X h t f l : ℕ}

private theorem exact_value (he : V*(M*q)+W*T=U*10^h+V*S)
    (hq : B*q=P*10^t+1) (hh : X ∣ 10^h) (ht : X ∣ 10^t)
    (h₁ : V*M+B*W*T<X) (h₂ : B*V*S<X) :
    V*M+B*W*T=B*V*S := by
  have hd := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hh (B*U))
  have hd' := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right ht (V*M*P))
  have hr : V*M*P*10^t+(V*M+B*W*T)=B*U*10^h+B*V*S := by
    linear_combination B*he - V*M*hq
  have a := hd'.add_right (V*M+B*W*T)
  have b := hd.add_right (B*V*S)
  rw [hr,zero_add] at a
  rw [zero_add] at b
  exact (a.symm.trans b).eq_of_lt_of_lt h₁ h₂

theorem ratio (hb : 0<B) (hg : B.Coprime M) (hv : V.Coprime T)
    (he : V*M+B*W*T=B*V*S) : V=B*Nat.gcd W V := by
  have hd : B ∣ V*M := (Nat.dvd_add_iff_left
    (dvd_mul_of_dvd_left (dvd_mul_right B W) T)).mpr
    (he ▸ dvd_mul_of_dvd_left (dvd_mul_right B V) S)
  obtain ⟨g,hg'⟩ := hg.dvd_of_dvd_mul_right hd
  have h : g*M+W*T=V*S := by
    apply Nat.eq_of_mul_eq_mul_left hb
    linear_combination he - M*hg'
  have hd' : g ∣ V := by rw [hg']; exact dvd_mul_left _ _
  have hT : g ∣ W*T := (Nat.dvd_add_iff_right (dvd_mul_right g M)).mpr
    (by rw [h]; exact dvd_mul_of_dvd_left hd' S)
  have hgf : g ∣ Nat.gcd W V :=
    Nat.dvd_gcd ((Nat.Coprime.of_dvd_left hd' hv).dvd_of_dvd_mul_right hT) hd'
  have hD := Nat.gcd_dvd_right W V
  have hM : Nat.gcd W V ∣ g*M :=
    (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left W V) T)).mpr
      (by rw [h]; exact dvd_mul_of_dvd_left hD S)
  have hcf := Nat.dvd_gcd hM hD
  rw [hg',mul_comm B,Nat.gcd_mul_left,hg.symm.gcd_eq_one,mul_one,mul_comm g B,← hg'] at hcf
  rw [← Nat.dvd_antisymm hgf hcf]
  exact hg'

theorem recover (hm : 2 ≤ M) (hq : q.Prime)
    (hmax : ∀ p ∈ M.primeFactors, p < q) (ha : a (M*q)=M*q)
    (he : V*(M*q)+W*10^l=U*10^h+V*S) (hv : V+1=10^f) (hf : 0<f)
    (h₁ : V*M+(M-10)*W*10^l < min (10^h) (shift q))
    (h₂ : (M-10)*V*S < min (10^h) (shift q)) :
    V=(M-10)*Nat.gcd W V ∧ period M ∣ f := by
  have hq' := (last_prime_iff hm hq hmax).mp ha
  have hb := (prefix_range hq hq').1
  have hd : fits M (Nat.digits 10 q).length := ⟨q,hq'.symm⟩
  have hg : (M-10).Coprime M := by
    have h := (coprime hd).symm
    have ht := Nat.coprime_self_add_right.mpr h
    rwa [Nat.sub_add_cancel (by omega : 10 ≤ M)] at ht
  have ht : V.Coprime 10 := by
    have hd' : 10 ∣ V+1 := by rw [hv]; exact dvd_pow_self _ hf.ne'
    exact Nat.Coprime.of_dvd_right hd' (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
  have hh : min (10^h) (shift q) ∣ 10^h ∧ min (10^h) (shift q) ∣ shift q := by
    unfold shift
    rcases le_total h (Nat.digits 10 q).length with h'|h'
    · rw [min_eq_left (Nat.pow_le_pow_right (by decide) h')]
      exact ⟨dvd_refl _,pow_dvd_pow _ h'⟩
    rw [min_eq_right (Nat.pow_le_pow_right (by decide) h')]
    exact ⟨pow_dvd_pow _ h',dvd_refl _⟩
  have h := ratio (by omega : 0<M-10) hg (ht.pow_right l)
    (exact_value he hq' hh.1 hh.2 h₁ h₂)
  refine ⟨h,order_iff.mpr ?_⟩
  rw [← hv,Nat.add_sub_cancel,h]
  exact dvd_mul_right _ _

end DecimalFixedPoint.Tiles
