import SplitChoice

/-! # A bounded integer attached to a large difference of decimal lengths -/

namespace DecimalFixedPoint.Affine

variable {M A x y T k : ℕ}

theorem Good.unit_ten (hg : Good M) : M.Coprime 10 :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr hg.1).symm.mul_right
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hg.2).symm

theorem small_root (hm : 0 < M) (hl : 100*A < M)
    (ht : M^3 ≤ 10*T^2) (hs : x+y=T*(M+100)) (hp : x*y=M^2*A) (ho : y ≤ x) :
    50*T*y < M^2 ∧ y^2 < M := by
  have hy : 50*T*y < M^2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=M)
    calc
      50*T*y*M ≤ 100*(x*y) := by
        have h' : T*M ≤ 2*x := by nlinarith
        nlinarith only [Nat.mul_le_mul_right (50*y) h']
      _ < M^2*M := by
        rw [hp]
        nlinarith only [Nat.mul_lt_mul_of_pos_left hl (pow_pos hm 2)]
  refine ⟨hy,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=M^3)
  calc
    M^3*y^2 ≤ (4*T*y)^2 := by
      nlinarith only [Nat.mul_le_mul_right (y^2) ht, Nat.zero_le (T^2*y^2)]
    _ < (M^2)^2 := Nat.pow_lt_pow_left (by nlinarith) (by decide)
    _ = M^3*M := by ring

theorem small_parameter (ha : 0 < A) (hl : 100*A < M)
    (hy : y^2 < M)
    (hs : x+y=T*(M+100)) (hp : x*y=M^2*A) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 100 ∧
      k+M*A=T*y+100*A ∧ k*(M+100)=y^2+10000*A ∧
      10000*T*y+M*y^2=k*M^2+100*y^2 := by
  have h : (T*y+100*A)*(M+100)=M*A*(M+100)+(y^2+10000*A) := by
    linear_combination hp - y*hs
  have hlt : M*A < T*y+100*A := by
    apply Nat.lt_of_mul_lt_mul_right (a:=M+100)
    rw [h]
    have : 0 < 10000*A := by positivity
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hlt.le
  have he : k*(M+100)=y^2+10000*A := by
    rw [hk,add_mul] at h
    exact Nat.add_left_cancel h
  refine ⟨k,by omega,?_,by omega,he,?_⟩
  · apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a:=M+100)
    rw [Nat.succ_eq_add_one]
    rw [he]
    nlinarith only [hl,hy]
  linear_combination 100*he - M*he + 10000*hk

theorem parameter_distinct (hg : Good M) (hk : 0 < k) (hk' : k ≤ 100)
    (he : k*(M+100)=y^2+10000*A) : y^2 ≠ 400*k := by
  intro h
  have hd : 10000 ∣ k*M := by
    rw [mul_add,h] at he
    have e : k*M+100*k=400*k+10000*A := by nlinarith only [he]
    have f : k*M=300*k+10000*A := by omega
    have h100 : 100 ∣ k := (hg.unit_ten.symm.pow_left 2).dvd_of_dvd_mul_right (by
      rw [f]; exact ⟨3*k+100*A,by ring⟩)
    rw [f]
    exact dvd_add (by obtain ⟨l,rfl⟩ := h100; exact ⟨3*l,by ring⟩) (by
      exact ⟨A,by ring⟩)
  have h' := Nat.le_of_dvd hk ((hg.unit_ten.symm.pow_left 4).dvd_of_dvd_mul_right hd)
  norm_num at h'
  omega

end DecimalFixedPoint.Affine
