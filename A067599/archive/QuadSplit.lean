import TileSeries

/-! # Three factors of the odd part of a geometric sum in base 10000 -/

namespace DecimalFixedPoint.Quads
open Tiles

variable {c R T U : ℕ}

private theorem sum_dvd {x : ℕ} (ho : Odd c) : x+1 ∣ x^c+1 := by
  obtain ⟨j,rfl⟩ := ho
  have h : x^2 ≡ 1 [MOD x+1] := by
    have he : x^2+x=(x+1)*x := by ring
    have h₁ : x^2+x ≡ 1+x [MOD x+1] := by
      rw [he,add_comm 1]
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
    exact Nat.ModEq.add_right_cancel' x h₁
  have hh := ((h.pow j).mul_right x).add_right 1
  rw [one_pow,one_mul,←pow_mul,←pow_succ] at hh
  exact Nat.modEq_zero_iff_dvd.mp (hh.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))

structure Split (c R T U : ℕ) : Prop where
  odd : Odd c
  first : 9*R+1=10^c
  second : 11*T=10^c+1
  third : 101*U=(10^c)^2+1
  prod : series 4 c=R*T*U
  rm : R%80=71
  tm : T%80=51
  um : U%80=61

theorem split_sum (ho : Odd c) (hl : 5≤c) : ∃ R T U, Split c R T U := by
  let R := series 1 c
  have hR : 9*R+1=10^c := by simpa [R] using series_eq 1 c
  obtain ⟨T,hT⟩ := sum_dvd (x:=10) ho
  obtain ⟨U,hU⟩ := sum_dvd (x:=100) ho
  rw [show 100=10^2 by decide,←pow_mul,mul_comm 2, pow_mul] at hU
  have ht : 11*T=10^c+1 := hT.symm
  have hu : 101*U=(10^c)^2+1 := hU.symm
  have h80 := dvd_trans (by decide : 80 ∣ 10^4) (pow_dvd_pow 10 (show 4≤c by omega))
  have hs := dvd_pow h80 (by decide : (2:ℕ)≠0)
  refine ⟨R,T,U,ho,hR,ht,hu,?_,by omega,by omega,by omega⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 10^4-1 by decide)
  suffices hh : (10^4-1)*series 4 c+1=(10^4-1)*(R*T*U)+1 by omega
  rw [series_eq,mul_comm 4,pow_mul]
  calc
    (10^c)^4 = 9*R*(10^c+1)*((10^c)^2+1)+1 := by rw [←hR];ring
    _ = (10^4-1)*(R*T*U)+1 := by
      rw [←ht,←hu,show 10^4-1=9999 by decide]
      ring

end DecimalFixedPoint.Quads
