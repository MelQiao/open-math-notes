import PrefixCRT

/-! # A valid progression for the original prime-factor encoding -/

namespace DecimalFixedPoint.Period
open OeisA67599 Progression

theorem symbol_root {A B G H j p : ℕ} (hp : p.Prime) (hd : p ∣ B)
    (he : G*A = 10*B+H)
    (hw : ∃ v : ZMod p, v ≠ 0 ∧ v^2 = -(G:ZMod p)*H*10^j) :
    ∃ w : ZMod p, (A:ZMod p)*10^j*w^2+1 = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨v,hv,hv'⟩ := hw
  have hg := congrArg (Nat.cast : ℕ → ZMod p) he
  push_cast at hg
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,mul_zero,zero_add] at hg
  refine ⟨(G:ZMod p)*v⁻¹,?_⟩
  calc
    _ = -(v^2)*(v⁻¹)^2+1 := by rw [hv',← hg]; ring
    _ = 0 := by rw [neg_mul,← mul_pow,mul_inv_cancel₀ hv,one_pow,neg_add_cancel]

theorem prefix_progression {u l s N u₀ t j : ℕ} {P : Finset ℕ} {h : ℕ → ℕ}
    (pu : u.Prime) (pl : l.Prime) (hs : 2 ≤ s) (hN : s < N)
    (hu : 39*10^s ≤ 100*u) (hv : 100*u ≤ 40*10^s)
    (hl : 3*10^N ≤ 10*l) (hr : 10*l ≤ 7*10^N)
    (h₀ : denom t ∣ poly u₀) (hu₀ : u ≡ u₀ [MOD denom t])
    (hs' : width t ∣ s) (hN' : width t ∣ N+1) (hj : width t ∣ j+1) (hj' : 1 ≤ j)
    (hp : ∀ p ∈ P, p.Prime) (h10 : ∀ p ∈ P, ¬p ∣ 10)
    (he : ∀ p ∈ P, p-1 = 2*h p) (hc : ∀ p ∈ P, (2*width t).Coprime (h p))
    (ho : ∀ p ∈ P, h p ∣ orderOf (10 : ZMod p))
    (ht : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (h p).Coprime (h q)) :
    let G := 4782969*u
    let H := G*(3140*10^s+10*u+1)*10^(N+1)+G+100
    let m := G*l
    let R := ∏ p ∈ P, h p
    m-10 = denom t*∏ p ∈ P, p →
    (denom t).Coprime (∏ p ∈ P, p) →
    (∀ p ∈ P, ∃ v : ZMod p, v ≠ 0 ∧ v^2 = -(G:ZMod p)*H*10^(j+1)) →
    denom t*(2*width t*R) ≤ 2*width t*(m-10) ∧
      ∃ k < R, ∀ i : ℕ, let d := j+2*width t*(k+R*i)
        fits m d ∧ (Nat.digits 10 (term m d)).length = d := by
  intro G H m R hB hco hw
  obtain ⟨_,ha,ha₁,ha₂,_⟩ := variable_prefix pu pl hs hN hu hv hl hr
  change a m = _ at ha
  change 10*a m+10 < m at ha₁
  have ha' : G*a m = 10*(m-10)+H := by
    have hg : G*a m+100 = 10*m+H := by
      rw [ha]
      unfold m H
      ring
    omega
  have hd : denom t ∣ m-10 := hB ▸ dvd_mul_right _ _
  have hgc : (denom t).Coprime G := by
    apply Nat.coprime_of_dvd
    intro p hpr hpd hpg
    have hpm : p ∣ m := dvd_mul_of_dvd_left hpg l
    have hd10 := Nat.dvd_sub hpm (hpd.trans hd)
    rw [show m-(m-10) = 10 by omega] at hd10
    have hh : 10 < C := by decide
    exact Nat.not_dvd_of_pos_of_lt (by decide) (hh.trans (larger hpr hpd)) hd10
  have hhh : denom t ∣ H+G := by
    have hh : denom t ∣ H*10^(j+1)+G := class_fits h₀ hu₀ hs' hN' hj
    obtain ⟨b,hb⟩ := hj
    have hq := (((rep_eq_one t).pow b).mul_left H).add_right G
    rw [← pow_mul,← hb,one_pow,mul_one] at hq
    exact (hq.dvd_iff (dvd_refl _)).mp hh
  have hap := plus_one ha' hd hgc hhh
  have hroot : ∀ p ∈ P, ∃ w : ZMod p, (a m:ZMod p)*10^(j+1)*w^2+1 = 0 := by
    intro p hpp
    refine symbol_root (hp p hpp) ?_ ha' (hw p hpp)
    rw [hB]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x => x) hpp) _
  obtain ⟨k,hk,hk'⟩ := combine hB hco (rep_eq_one t) hap hj hp h10 he hc ho ht hroot
  refine ⟨step_bound hB he,k,hk,fun i => ⟨hk' i,?_⟩⟩
  exact digits (hk' i) (hj'.trans (Nat.le_add_right _ _)) ha₁ ha₂

#print axioms symbol_root
#print axioms prefix_progression

end DecimalFixedPoint.Period
