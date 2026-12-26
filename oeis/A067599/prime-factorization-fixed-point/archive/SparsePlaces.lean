import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! # Rotating three decimal positions into two thirds of the circle -/

namespace DecimalFixedPoint.SparseDigits

variable {D i j k t : ℕ}

private theorem circle (hi : i<D) (hj : j<D) (hk : k<D)
    (hij : i≤j) (hjk : j≤k) :
    ∃ t : ℕ, t ≤ D ∧ (i+t)%D ≤ 2*D/3 ∧ (j+t)%D ≤ 2*D/3 ∧ (k+t)%D ≤ 2*D/3 := by
  by_cases h : k-i ≤ 2*D/3
  · refine ⟨D-i,by omega,?_⟩
    rw [Nat.add_sub_of_le hi.le,Nat.mod_self,
      show j+(D-i)=j-i+D by omega,show k+(D-i)=k-i+D by omega,
      Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : j-i<D),
      Nat.mod_eq_of_lt (by omega : k-i<D)]
    omega
  by_cases h' : D-j+i ≤ 2*D/3
  · refine ⟨D-j,by omega,?_⟩
    rw [Nat.add_sub_of_le hj.le,Nat.mod_self,Nat.mod_eq_of_lt (by omega : i+(D-j)<D),
      show k+(D-j)=k-j+D by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : k-j<D)]
    omega
  refine ⟨D-k,by omega,?_⟩
  rw [Nat.add_sub_of_le hk.le,Nat.mod_self,Nat.mod_eq_of_lt (by omega : i+(D-k)<D),
    Nat.mod_eq_of_lt (by omega : j+(D-k)<D)]
  omega

theorem rotate (hD : 0<D) (i j k : ℕ) :
    ∃ t : ℕ, t ≤ D ∧ (i+t)%D ≤ 2*D/3 ∧ (j+t)%D ≤ 2*D/3 ∧ (k+t)%D ≤ 2*D/3 := by
  have hi := Nat.mod_lt i hD
  have hj := Nat.mod_lt j hD
  have hk := Nat.mod_lt k hD
  have shift (x t : ℕ) : (x+t)%D=(x%D+t)%D := (Nat.mod_add_mod x D t).symm
  simp_rw [shift i,shift j,shift k]
  rcases le_total (i%D) (j%D) with hij|hji
  · rcases le_total (j%D) (k%D) with hjk|hkj
    · exact circle hi hj hk hij hjk
    rcases le_total (i%D) (k%D) with hik|hki
    · obtain ⟨t,a,b,c,d⟩ := circle hi hk hj hik hkj
      exact ⟨t,a,b,d,c⟩
    obtain ⟨t,a,b,c,d⟩ := circle hk hi hj hki hij
    exact ⟨t,a,c,d,b⟩
  rcases le_total (i%D) (k%D) with hik|hki
  · obtain ⟨t,a,b,c,d⟩ := circle hj hi hk hji hik
    exact ⟨t,a,c,b,d⟩
  rcases le_total (j%D) (k%D) with hjk|hkj
  · obtain ⟨t,a,b,c,d⟩ := circle hj hk hi hjk hki
    exact ⟨t,a,d,b,c⟩
  obtain ⟨t,a,b,c,d⟩ := circle hk hj hi hkj hji
  exact ⟨t,a,d,c,b⟩

end DecimalFixedPoint.SparseDigits
