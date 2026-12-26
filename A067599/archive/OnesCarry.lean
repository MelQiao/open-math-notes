import OnesPrefix

/-! # The carry in the last two blocks when the largest prime is a repunit -/

namespace DecimalFixedPoint.Ones

open OeisA67599

variable {M r q A R K T z Q : ℕ}

private theorem residue (hq : 9*q+1=Q) (hd : 100 ∣ Q)
    (hk : K*q=100*A*R+100*r+11) : K%100=1 := by
  obtain ⟨d,hd⟩ := hd
  obtain ⟨w,hw⟩ : ∃ w, q=100*w+11 := by
    refine ⟨q/100,?_⟩
    omega
  rw [hw] at hk
  have he : 100*(K*w)+11*K=100*(A*R)+100*r+11 := by linear_combination hk
  omega

theorem carry (hm : 2 ≤ M) (hr : r.Prime) (hq : q.Prime) (hl : 11 < q)
    (hrq : r < q) (hmax : ∀ x ∈ M.primeFactors, x < r) (ha : a (M*r*q)=M*r*q)
    (hd : 9*q+1=shift q) (ht : shift q=T*shift r) :
    ∃ K z, 0 < K ∧ K%100=1 ∧ M*r=K*shift q+1 ∧
      K*T=900*a M+z ∧ K*T<M ∧ z*shift r=900*r+99+K ∧ 90 < z ∧
      z%100=T%100 ∧ (1000 ∣ T → z%1000=100*(a M%10)) := by
  have hb (x : ℕ) (hx : x ∈ (M*r).primeFactors) : x < q := by
    have hxp := Nat.prime_of_mem_primeFactors hx
    rcases hxp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hx) with h|h
    · exact (hmax _ (Nat.mem_primeFactors.mpr ⟨hxp,h,by omega⟩)).trans hrq
    exact ((Nat.prime_dvd_prime_iff_eq hxp hr).mp h).trans_lt hrq
  obtain ⟨K,hK,h₁,h₂⟩ := cofactor (hm.trans (Nat.le_mul_of_pos_right M hr.pos)) hq hb ha hd
  rw [append_prime hm hr hmax] at h₂
  have he : K*q=100*a M*shift r+100*r+11 := by linear_combination h₂
  have h₀ : 2 ≤ (Nat.digits 10 q).length := by
    by_contra! h
    have hh := long hq hl hd
    have := Nat.pow_le_pow_right (by decide : 0 < 10) h.le
    unfold shift at hh
    omega
  have hres := residue hd (pow_dvd_pow 10 h₀) he
  have heq : K*T*shift r=900*a M*shift r+900*r+99+K := by
    rw [ht] at hd
    linear_combination 9*he - K*hd
  have hlt : K*T < M := by
    apply Nat.lt_of_mul_lt_mul_right (a := shift r)
    have hh := Nat.mul_le_mul_left M (lt_shift r).le
    rw [mul_assoc,← ht]
    omega
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show 900*a M ≤ K*T by
    exact (Nat.lt_of_mul_lt_mul_right (a := shift r) (by omega)).le)
  rw [hz,add_mul] at heq
  have hz' : z*shift r=900*r+99+K := by omega
  refine ⟨K,z,hK,hres,h₁,hz,hlt,hz',?_,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a := shift r)
    have := shift_le hr.pos
    omega
  · have hu := congrArg (· % 100) hz
    simpa only [Nat.mul_mod K T, hres,one_mul,Nat.mod_mod,Nat.add_mod,
      Nat.mul_mod 900 (a M),show 900%100=0 by decide,zero_mul,Nat.zero_mod,zero_add]
      using hu.symm
  · intro h
    obtain ⟨d,hd'⟩ := dvd_mul_of_dvd_right h K
    omega

theorem master (h₁ : M*r=K*Q+1) (hz : K*T=900*A+z) (hu : z*R=900*r+99+K)
    (ht : Q=T*R) :
    M*z*Q=(810000*A+900*z)*Q + M*(900*A+z+99*T)+900*T := by
  linear_combination 900*T*h₁ + (900*Q+M)*hz + M*T*hu + M*z*ht

end DecimalFixedPoint.Ones
