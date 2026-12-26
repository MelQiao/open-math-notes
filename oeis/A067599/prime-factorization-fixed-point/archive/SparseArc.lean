import SparsePlaces

/-! # Rotate two of three positions into a semicircle with room for the third -/

namespace DecimalFixedPoint.SparseDigits

variable {D i j k t : ℕ}

private theorem half_ordered (hj : j<D) (hk : k<D) (h : j≤k) :
    ∃ t : ℕ, t≤D ∧ (j+t)%D ≤ D/2 ∧ (k+t)%D ≤ D/2 := by
  by_cases hs : k-j≤D/2
  · refine ⟨D-j,by omega,?_⟩
    rw [Nat.add_sub_of_le hj.le,Nat.mod_self,show k+(D-j)=k-j+D by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : k-j<D)]
    omega
  refine ⟨D-k,by omega,?_⟩
  rw [Nat.add_sub_of_le hk.le,Nat.mod_self,Nat.mod_eq_of_lt (by omega : j+(D-k)<D)]
  omega

private theorem half (hD : 0<D) (j k : ℕ) :
    ∃ t : ℕ, t≤D ∧ (j+t)%D ≤ D/2 ∧ (k+t)%D ≤ D/2 := by
  have shift (x t : ℕ) : (x+t)%D=(x%D+t)%D := (Nat.mod_add_mod x D t).symm
  simp_rw [shift j,shift k]
  rcases le_total (j%D) (k%D) with h|h
  · exact half_ordered (Nat.mod_lt _ hD) (Nat.mod_lt _ hD) h
  obtain ⟨t,ht,h₁,h₂⟩ := half_ordered (Nat.mod_lt _ hD) (Nat.mod_lt _ hD) h
  exact ⟨t,ht,h₂,h₁⟩

/-- The distinguished position i only needs to stay away from the last four places. -/
theorem rotate_half (hD : 14≤D) (i j k : ℕ) :
    ∃ t : ℕ, t≤D ∧ (i+t)%D ≤ D-5 ∧ (j+t)%D ≤ D/2+5 ∧ (k+t)%D ≤ D/2+5 := by
  obtain ⟨t,ht,hj,hk⟩ := half (by omega : 0<D) j k
  by_cases hs : (i+t)%D ≤ D-5
  · exact ⟨t,ht,hs,by omega,by omega⟩
  have hm := Nat.mod_lt (i+t) (by omega : 0<D)
  have add (x : ℕ) : (x+(t+5)%D)%D=((x+t)%D+5)%D := by
    rw [Nat.add_mod_mod,←Nat.add_assoc,Nat.mod_add_mod]
  refine ⟨(t+5)%D,(Nat.mod_lt _ (by omega : 0<D)).le,?_,?_,?_⟩
  · rw [add,show (i+t)%D+5=((i+t)%D+5-D)+D by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : (i+t)%D+5-D<D)]
    omega
  · rw [add];exact (Nat.mod_le _ _).trans (by omega)
  rw [add];exact (Nat.mod_le _ _).trans (by omega)

end DecimalFixedPoint.SparseDigits

