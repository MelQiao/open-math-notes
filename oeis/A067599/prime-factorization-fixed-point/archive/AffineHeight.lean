import AffineFree
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination

/-! # A lower bound for the height of an affine description of the middle prime -/

namespace DecimalFixedPoint.Affine

variable {M A d i j u W R Q B a c r L : ℕ} {v b : ℤ}

/-- Evaluate at the signed fraction v/u, clearing all denominators. -/
def evalAt (M A d i j u : ℕ) (v : ℤ) : ℤ :=
  10^j*(M:ℤ)*u^(d+1)+10^(i+1)*v^d*(10*M*A*v+((M:ℤ)+100)*u)

theorem nonzero (hf : Free M A) (hm : 0 < M) (hd : 1 ≤ d) (hu : 0 < u) :
    evalAt M A d i j u v ≠ 0 := by
  unfold evalAt
  rcases le_or_gt 0 v with h|h
  · exact ne_of_gt (by positivity)
  intro he
  let y := v.natAbs
  have hy : 0 < y := Int.natAbs_pos.mpr h.ne
  have hv : v = -(y:ℤ) := by omega
  rw [hv,neg_pow,neg_one_pow_eq_pow_mod_two] at he
  apply hf d i j u y hd hu hy
  unfold Root Balance first second third
  rcases (show d%2=0 ∨ d%2=1 by omega) with h₀|h₁
  · refine Or.inl ⟨h₀,?_⟩
    rw [h₀,pow_zero] at he
    zify
    linear_combination -he
  · refine Or.inr ⟨h₁,?_⟩
    rw [h₁,pow_one] at he
    zify
    linear_combination he

theorem divides (hb : B ∣ M+10*Q*(10*M*A*R+(M+100)))
    (hq : 10^j*Q=10^i*R^d) (hc : (u:ℤ)*R ≡ v [ZMOD B]) :
    (B:ℤ) ∣ evalAt M A d i j u v := by
  have he : (B:ℤ) ∣ (M:ℤ)+10*Q*(10*M*A*R+(M+100)) := by exact_mod_cast hb
  have hq' : (10:ℤ)^j*Q=10^i*(R:ℤ)^d := by exact_mod_cast hq
  apply Int.modEq_zero_iff_dvd.mp
  have h := (hc.symm.pow d).mul_left (10^(i+1))
  have hh := (hc.symm.mul_left (10*M*A)).add_right (((M:ℤ)+100)*u)
  refine Int.ModEq.trans ((h.mul hh).add_left (10^j*(M:ℤ)*u^(d+1))) ?_
  have hid :
      10^j*(M:ℤ)*u^(d+1)+10^(i+1)*((u:ℤ)*R)^d*(10*M*A*((u:ℤ)*R)+((M:ℤ)+100)*u)
      = 10^j*(u:ℤ)^(d+1)*((M:ℤ)+10*Q*(10*M*A*R+(M+100))) := by
    rw [mul_pow]
    linear_combination -10 * (u:ℤ)^(d+1)*(10*M*A*R+(M+100))*hq'
  rw [hid]
  exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right he _)

theorem bound (hu : u ≤ W) (hv : v.natAbs ≤ W) :
    (evalAt M A d i j u v).natAbs ≤
      10^(max i j)*W^(d+1)*(M+100*M*A+10*(M+100)) := by
  have hi := Nat.pow_le_pow_right (by decide : 0<10) (le_max_left i j)
  have hj := Nat.pow_le_pow_right (by decide : 0<10) (le_max_right i j)
  unfold evalAt
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul]
  refine (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _))).trans ?_
  have hm : ((M:ℤ)+100).natAbs=M+100 := by omega
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,hm,
    show (10:ℤ).natAbs=10 from rfl]
  calc
    _ ≤ 10^(max i j)*M*W^(d+1)+10^(max i j)*10*W^d*(10*M*A*W+(M+100)*W) := by
      rw [pow_succ 10 i]
      exact Nat.add_le_add
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hj) (Nat.pow_le_pow_left hu _))
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 10 hi) (Nat.pow_le_pow_left hv d))
          (Nat.add_le_add (Nat.mul_le_mul_left _ hv) (Nat.mul_le_mul_left _ hu)))
    _ = _ := by ring


theorem height (hf : Free M A) (hm : 110 ≤ M) (hr : 0 < r)
    (hb : M*r-10 ∣ M+10*Q*(10*M*A*shift r+(M+100)))
    (hd : 1 ≤ d) (hq : 10^j*Q=10^i*(shift r)^d)
    (h : (c:ℤ)*r=(a:ℤ)*shift r+b) (ha : 0<a)
    (ha' : a ≤ L) (hb' : b.natAbs ≤ L) (hc' : c ≤ L) :
    shift r ≤ 1100*(A+1)*10^(max i j)*((M+10)*L)^(d+1) := by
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
  have hh := (Nat.le_of_dvd (Int.natAbs_pos.mpr (nonzero hf hp hd (Nat.mul_pos hp ha)))
    (Int.natAbs_dvd_natAbs.mpr (divides hb hq hc))).trans (bound hu hv)
  rw [Int.natAbs_natCast] at hh
  have hx' : M*shift r ≤ 11*(M*r-10) := by
    have hy := Nat.mul_le_mul_left M (shift_le hr)
    rw [mul_left_comm] at hy
    omega
  have hz : M+100*M*A+10*(M+100) ≤ 100*M*(A+1) := by
    rw [mul_add,mul_add,mul_one]
    omega
  apply Nat.le_of_mul_le_mul_left _ hp
  exact (hx'.trans (Nat.mul_le_mul_left 11 hh)).trans
    ((Nat.mul_le_mul_left 11 (Nat.mul_le_mul_left _ hz)).trans (le_of_eq (by ring)))

theorem same (hf : Free M A) (hm : 110 ≤ M) (hm' : M < 10^10)
    (hA : 100*A+100 < M) (hr : 0 < r)
    (hb : M*r-10 ∣ M+10*shift r*(10*M*A*shift r+(M+100)))
    (h : (c:ℤ)*r=(a:ℤ)*shift r+b) (ha : 0<a)
    (ha' : a ≤ L) (hb' : b.natAbs ≤ L) (hc' : c ≤ L) :
    shift r < 10^32*L^2 := by
  have hh := height (d:=1) (i:=0) (j:=0) hf hm hr hb (by decide)
    (by rw [pow_one]) h ha ha' hb' hc'
  simp only [max_self,pow_zero,mul_one,mul_pow] at hh
  have hc : 1100*(A+1)*(M+10)^(1+1) < 10^32 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 1100
      (show A+1≤10^8 by omega)) (Nat.pow_le_pow_left
      (show M+10 ≤ 2*10^10 by omega) _)) (by decide)
  rw [← mul_assoc] at hh
  exact hh.trans_lt (Nat.mul_lt_mul_of_pos_right hc (pow_pos (ha.trans_le ha') _))

end DecimalFixedPoint.Affine
