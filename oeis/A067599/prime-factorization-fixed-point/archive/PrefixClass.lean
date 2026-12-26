import PrefixSquare

/-! # A unit residue class for the free prime of the prefix -/

namespace DecimalFixedPoint.Period

def poly (u : ℕ) := 47829690*u^2 + 15032871567*u + 100

theorem unit_small {k : ℕ} (t : ℕ) (hk : 0 < k) (hc : k < C) : k.Coprime (denom t) := by
  apply Nat.coprime_of_dvd
  intro p hp hd he
  exact Nat.not_dvd_of_pos_of_lt hk (hc.trans (larger hp he)) hd

theorem linear {D a b c : ℕ} (hp : 0 < D) (hu : a.Coprime D) :
    ∃ u : ℕ, a*u+b ≡ c [MOD D] := by
  let : NeZero D := ⟨hp.ne'⟩
  obtain ⟨v,hv⟩ := ((ZMod.isUnit_iff_coprime _ _).mpr hu).exists_right_inv
  refine ⟨(v*((c:ZMod D)-b)).val,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,← mul_assoc,hv,one_mul,sub_add_cancel]

private theorem to_root {D x : ℕ} (hp : 0 < D) (hx : x^2 ≡ C [MOD D])
    (hu : Nat.Coprime 95659380 D) (hco : Nat.Coprime 191318760 D) :
    ∃ u : ℕ, D ∣ poly u := by
  obtain ⟨u,he⟩ := linear (b:=15032871567) (c:=2187*x) hp hu
  have hs := he.pow 2
  have ha := hx.mul_left 4782969
  rw [show (2187*x)^2 = 4782969*x^2 by ring,
    show (95659380*u+15032871567)^2 = 191318760*poly u+4782969*C by
      unfold poly C
      ring] at hs
  have hb := hs.trans ha
  have hc : 191318760*poly u ≡ 0 [MOD D] :=
    Nat.ModEq.add_right_cancel' (4782969*C) (by rw [zero_add]; exact hb)
  exact ⟨u,hco.symm.dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp hc)⟩

theorem unit_root (t : ℕ) : ∃ u : ℕ, u.Coprime (denom t) ∧ denom t ∣ poly u := by
  obtain ⟨x,hx⟩ := root_disc t
  obtain ⟨u,hu⟩ := to_root (denom_pos t) hx
    (unit_small t (by decide) (by decide)) (unit_small t (by decide) (by decide))
  refine ⟨u,Nat.coprime_of_dvd ?_,hu⟩
  intro r hr hru hrd
  have ha := dvd_trans hrd hu
  unfold poly at ha
  have hb := dvd_add (dvd_mul_of_dvd_right (dvd_pow hru (by decide : 2 ≠ 0)) 47829690)
    (dvd_mul_of_dvd_right hru 15032871567)
  have hc : 100 < C := by decide
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 100) (hc.trans (larger hr hrd))
    ((Nat.dvd_add_right hb).mp ha)

theorem class_fits {t u₀ u s N d : ℕ} (h₀ : denom t ∣ poly u₀) (hu : u ≡ u₀ [MOD denom t])
    (hs : width t ∣ s) (hN : width t ∣ N+1) (hd : width t ∣ d+1) :
    let G := 4782969*u
    let H := G*(3140*10^s+10*u+1)*10^(N+1)+G+100
    denom t ∣ H*10^(d+1)+G := by
  have rep {k : ℕ} (h : width t ∣ k) : 10^k ≡ 1 [MOD denom t] := by
    obtain ⟨b,rfl⟩ := h
    rw [pow_mul,← one_pow b]
    exact (rep_eq_one t).pow b
  intro G H
  have hG := hu.mul_left 4782969
  have hH := (((hG.mul ((((rep hs).mul_left 3140).add (hu.mul_left 10)).add_right 1)).mul
    (rep hN)).add hG).add_right 100
  have he := (hH.mul (rep hd)).add hG
  rw [show (4782969*u₀*(3140*1+10*u₀+1)*1+4782969*u₀+100)*1+4782969*u₀ = poly u₀
    by unfold poly; ring] at he
  exact (he.dvd_iff (dvd_refl _)).mpr h₀

#print axioms unit_root
#print axioms class_fits

end DecimalFixedPoint.Period
