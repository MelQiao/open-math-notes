import QuadraticNeighbor

/-! # A decimal valuation bound valid for every extension degree -/

namespace DecimalFixedPoint.DecimalLift

variable {d B t q : ℤ} {h f p e : ℕ} {z β γ : Zsqrtd d}

private theorem shift_power {M : ℤ} (hm : M ∣ t) (n : ℕ) :
    (M:Zsqrtd d) ∣ alpha d t^n-1 := by
  obtain ⟨u,rfl⟩ := hm
  have hs : (M:Zsqrtd d) ∣ alpha d (M*u)-1 := by
    refine ⟨⟨0,u⟩,?_⟩
    apply Zsqrtd.ext <;>
      simp only [Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_mul,Zsqrtd.im_mul,
        Zsqrtd.re_intCast,Zsqrtd.im_intCast,Zsqrtd.re_one,Zsqrtd.im_one,alpha] <;> ring
  simpa only [one_pow] using hs.trans (sub_dvd_pow_sub_pow _ _ n)

private theorem shift_norm {x y : Zsqrtd d} {M : ℤ} (h : (M:Zsqrtd d) ∣ x-y) :
    M ∣ x.norm-y.norm := by
  obtain ⟨v,hv⟩ := h
  rw [sub_eq_iff_eq_add.mp hv]
  simp only [Zsqrtd.norm_def,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_add,Zsqrtd.im_add,
    Zsqrtd.re_intCast,Zsqrtd.im_intCast]
  exact ⟨M*(v.re^2-d*v.im^2)+2*(v.re*y.re-d*v.im*y.im),by ring⟩

private theorem avoid_power {M : ℤ} (hm : M ∣ t)
    (he : alpha d t^h=β*γ) (hb : ¬M ∣ (β^20-1).norm) :
    ¬M ∣ (γ^20-1).norm := by
  intro hu
  have hh : (M:Zsqrtd d) ∣ (β^20-1)-β^20*(1-γ^20) := by
    rw [show (β^20-1)-β^20*(1-γ^20)=(β*γ)^20-1 by ring,← he,← pow_mul]
    exact shift_power hm _
  have hv : (1-γ^20).norm=(γ^20-1).norm := by
    simp only [Zsqrtd.norm_def,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_one,Zsqrtd.im_one]
    ring
  have ht := shift_norm hh
  rw [Zsqrtd.norm_mul,hv] at ht
  have hw := dvd_add ht (dvd_mul_of_dvd_right hu (β^20).norm)
  rw [sub_add_cancel] at hw
  exact hb hw

private theorem nonzero (hd : d ≤ -2) (hp : Prime q) (hh : h ≠ 0)
    (hn : γ.norm=q^h) (hf : f ≠ 0) : (γ^(20*f)-1).norm ≠ 0 := by
  intro ha
  have hs : ∀ n : ℤ, d ≠ n*n := fun n => by have := mul_self_nonneg n;omega
  have ht := sub_eq_zero.mp ((Zsqrtd.norm_eq_zero hs _).mp ha)
  have hu := congrArg Zsqrtd.norm ht
  rw [norm_power,hn,Zsqrtd.norm_one,← pow_mul] at hu
  exact hp.not_dvd_one (hu ▸ dvd_pow_self q (mul_ne_zero hh (mul_ne_zero (by decide) hf)))

theorem quadratic_bound (hd : d ≤ -2) (hp : Prime q) (hf : f ≠ 0) (hh : h ≠ 0)
    (ht : 1-d*t^2=B*q) (hn : z.norm=q^f) (hy : ¬q ∣ z.im)
    (hB : B ≠ 0) (hb : β.norm=B^h) (hc : IsCoprime q B)
    (hi : IsCoprime B β.im) (hr : B ∣ β.im-β.re*t)
    (ha : 20 ∣ t) (hu : 20 ∣ β^20-1) (h₁ : p=2 ∨ p=5)
    (hv : (p:ℤ)^(e+1) ∣ t) (hw : ¬(p:ℤ)^(e+1) ∣ (β^20-1).norm) :
    padicValInt p (z-1).norm ≤ e+2*padicValNat p f := by
  have pp : p.Prime := by rcases h₁ with rfl|rfl <;> decide
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨γ,he⟩ := quadratic_split hb hi hr
  have h₂ : 20 ∣ γ^20-1 := by
    have h₃ := shift_power (d := d) ha (h*20)
    rw [Int.cast_ofNat,pow_mul,he,mul_pow] at h₃
    have h₄ := dvd_sub h₃ (dvd_mul_of_dvd_left hu (γ^20))
    rw [show β^20*γ^20-1-(β^20-1)*γ^20=γ^20-1 by ring] at h₄
    exact h₄
  have h₅ := avoid_power hv he hw
  have h₆ : (γ^20-1).norm ≠ 0 := fun h => h₅ (by rw [h];exact dvd_zero _)
  rw [← Int.natCast_pow,Int.natCast_dvd,padicValNat_dvd_iff_le
    (Int.natAbs_ne_zero.mpr h₆)] at h₅
  have h₇ := norm_neighbor hd hp hf ht hn hy hB hb hc he
  have h₈ := nonzero hd hp hh (quotient_norm hB hb ht he) hf
  have h₉ : padicValInt p (z-1).norm ≤ padicValInt p (γ^(20*f)-1).norm :=
    (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr h₈)).mp
      (pow_padicValNat_dvd.trans (Int.natAbs_dvd_natAbs.mpr h₇))
  rw [pow_mul,norm_lift h₁ hf h₂ h₆] at h₉
  change ¬e+1 ≤ padicValInt p (γ^20-1).norm at h₅
  omega

#print axioms quadratic_bound

end DecimalFixedPoint.DecimalLift
