import LocalEval

/-! # Recovering the factor M in the affine digit estimate -/

namespace DecimalFixedPoint.Affine

variable {M A d i j a c r Q L : ℕ} {b : ℤ}

private theorem divides_prefix {v : ℤ} : (M:ℤ) ∣ evalAt M A d i j (M*a) v := by
  unfold evalAt
  rw [Int.natCast_mul]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    (dvd_mul_of_dvd_right (dvd_add
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)) _)

/-- The lower bound uses coprimality with the prefix, in addition to
divisibility by the cofactor of the last digit block. -/
theorem sharper (hm : 110 ≤ M) (hA : 100*A+100 < M) (hr : 0 < r)
    (hco : M.Coprime (M*r-10))
    (hb : M*r-10 ∣ M+10*Q*(10*M*A*shift r+(M+100)))
    (hq : 10^j*Q=10^i*(shift r)^d)
    (h : (c:ℤ)*r=(a:ℤ)*shift r+b) (ha : 0<a)
    (ha' : a ≤ L) (hb' : b.natAbs ≤ L) (hc' : c ≤ L)
    (hn : evalAt M A d i j (M*a) (10*(c:ℤ)-M*b) ≠ 0) :
    shift r < 11*10^(max i j)*((M+10)*L)^(d+1) := by
  have hp : 0 < M := by omega
  have hx := hm.trans (Nat.le_mul_of_pos_right M hr)
  have hc : ((M*a:ℕ):ℤ)*shift r ≡ 10*(c:ℤ)-M*b [ZMOD (M*r-10:ℕ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(c:ℤ),?_⟩
    rw [Int.natCast_sub (by omega : 10 ≤ M*r)]
    push_cast
    linear_combination (M:ℤ)*h
  have hu := (Nat.mul_le_mul_left M ha').trans (Nat.mul_le_mul_right L (Nat.le_add_right M 10))
  have hv : (10*(c:ℤ)-M*b).natAbs ≤ (M+10)*L := by
    refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
      show (10:ℤ).natAbs=10 from rfl,add_mul,add_comm (M*L)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hc') (Nat.mul_le_mul_left _ hb')
  have h₁ := Int.natAbs_dvd_natAbs.mpr (divides hb hq hc)
  have h₂ := Int.natAbs_dvd_natAbs.mpr (divides_prefix (M:=M) (A:=A) (d:=d)
    (i:=i) (j:=j) (a:=a) (v:=10*(c:ℤ)-M*b))
  rw [Int.natAbs_natCast] at h₁ h₂
  have hh := (Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (hco.mul_dvd_of_dvd_of_dvd h₂ h₁)).trans (bound hu hv)
  have hx' : M*shift r ≤ 11*(M*r-10) := by
    have hy := Nat.mul_le_mul_left M (shift_le hr)
    rw [mul_left_comm] at hy
    omega
  have hz : M+100*M*A+10*(M+100) < M*M := by
    have hm' := Nat.mul_lt_mul_of_pos_left hA hp
    rw [mul_add,← mul_assoc,mul_comm M 100] at hm'
    omega
  have hl : 0<L := ha.trans_le ha'
  apply Nat.lt_of_mul_lt_mul_left (a:=M*M)
  calc
    _ = M*(M*shift r) := by ring
    _ ≤ M*(11*(M*r-10)) := Nat.mul_le_mul_left _ hx'
    _ = 11*(M*(M*r-10)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 11 hh
    _ < 11*(10^(max i j)*((M+10)*L)^(d+1)*(M*M)) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hz (by positivity)) (by decide)
    _ = _ := by ring

end DecimalFixedPoint.Affine

