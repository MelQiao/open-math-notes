import BalanceCode

/-! # Two different prefixes giving the same last prime -/

namespace DecimalFixedPoint.Shared

open OeisA67599

variable {M A m B C Y q r R x z L : ℕ}

/-- Write the difference of the complete prefix products as L times the
place value of the final block. The encoding difference is then L*q. -/
theorem offset (he : x*q=z*Y+1) (he' : B*q=C*Y+1) (hlt : B < x) :
    ∃ L, 0 < L ∧ x=B+L*Y ∧ z=C+L*q := by
  have hc : Nat.Coprime Y q := by
    apply Nat.Coprime.coprime_dvd_right (dvd_mul_left q B)
    rw [he',add_comm]
    exact (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_one_right _)
  have hd : Y ∣ (x-B)*q := by
    rw [Nat.sub_mul,he,he',Nat.add_sub_add_right,← Nat.sub_mul]
    exact dvd_mul_left _ _
  obtain ⟨L,hL⟩ := hc.dvd_of_dvd_mul_right hd
  have hx : x=B+L*Y := by rw [mul_comm L,← hL];omega
  have hy : 0 < Y := by by_contra! h;rw [show Y=0 by omega,mul_zero] at hx;omega
  refine ⟨L,?_,hx,?_⟩
  · by_contra! h
    rw [show L=0 by omega,zero_mul,add_zero] at hx
    omega
  apply Nat.eq_of_mul_eq_mul_right hy
  rw [hx] at he
  linarith only [he,he']

/-- Isolating one more prime forces the smaller prefix to grow. -/
theorem lower (hM : 2200 ≤ M) (hC : 21 ≤ C) (hm : m ≤ 100*C+10)
    (hB : 0 < B) (hR : r < R) (hr : R ∣ Y) (hL : 0 < L)
    (h₁ : M*r=m+L*Y) (h₂ : (A*R+r)*10+1=C+L*q) (he' : B*q=C*Y+1) :
    R ≤ M*L+M*C*B ∧ Y < M^2*(1+C*B) := by
  have hlarge : 10*m+M < M*C := by
    linarith only [hm,hC,Nat.mul_le_mul_right (C-1) hM,
      congrArg (M*·) (Nat.sub_add_cancel (by omega : 1 ≤ C)),
      Nat.sub_add_cancel (by omega : 1 ≤ C)]
  have he : 10*M*A*B*R + 10*L*B*Y + (10*m+M)*B = M*L+M*C*B+M*L*C*Y := by
    linarith only [congrArg (fun z => z*M*B) h₂,congrArg (fun z => z*10*B) h₁,
      congrArg (fun z => z*M*L) he']
  have hd : M*L+M*C*B ≡ (10*m+M)*B [MOD R] := by
    have hx := (Nat.modEq_zero_iff_dvd.mpr
      (show R ∣ 10*M*A*B*R+10*L*B*Y from
        dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hr _))).add_right ((10*m+M)*B)
    have hz := (Nat.modEq_zero_iff_dvd.mpr
      (show R ∣ M*L*C*Y from dvd_mul_of_dvd_right hr _)).add_left (M*L+M*C*B)
    rw [he,zero_add] at hx
    rw [add_zero] at hz
    exact hz.symm.trans hx
  have hlt : (10*m+M)*B < M*L+M*C*B :=
    (Nat.mul_lt_mul_of_pos_right hlarge hB).trans_le (Nat.le_add_left _ _)
  have hR' : R ≤ M*L+M*C*B :=
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ((Nat.modEq_iff_dvd' hlt.le).mp hd.symm)).trans
      (Nat.sub_le _ _)
  refine ⟨hR',Nat.lt_of_mul_lt_mul_left (a:=L) ?_⟩
  calc
    L*Y ≤ M*r := by omega
    _ < M*R := Nat.mul_lt_mul_of_pos_left hR (by omega)
    _ ≤ M*(M*L+M*C*B) := Nat.mul_le_mul_left _ hR'
    _ ≤ L*(M^2*(1+C*B)) := by
      linarith only [Nat.le_mul_of_pos_left (M^2*C*B) hL]

/-- For two fixed points ending in the same prime q, write the larger
cofactor as M*r, with r its final prime of multiplicity one. The other
cofactor m cannot be too small in terms of q and M. -/
theorem direct (hM : 2 ≤ M) (hm : 2 ≤ m) (hr : r.Prime) (hq : q.Prime)
    (hMr : ∀ p ∈ M.primeFactors, p < r) (hrq : r < q)
    (hmq : ∀ p ∈ m.primeFactors, p < q) (hlt : m < M*r)
    (he : a (M*r*q) = M*r*q) (he' : a (m*q) = m*q) :
    10*shift q < M^2*(1+a m*(m-10)) := by
  have hM' : 2 ≤ M*r := by omega
  have hq' : ∀ p ∈ (M*r).primeFactors, p < q := by
    intro p hp
    have hv := Nat.prime_of_mem_primeFactors hp
    rcases hv.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h|h
    · exact (hMr p (Nat.mem_primeFactors.mpr ⟨hv,h,by omega⟩)).trans hrq
    rw [(Nat.prime_dvd_prime_iff_eq hv hr).mp h]
    exact hrq
  have hx := (last_prime_iff hM' hq hq').mp he
  have hy := (last_prime_iff hm hq hmq).mp he'
  obtain ⟨hx',_⟩ := prefix_range hq hx
  obtain ⟨hy',hy''⟩ := prefix_range hq hy
  have hu : 2200 ≤ M := by
    rw [append_prime hM hr hMr] at hx'
    apply Nat.le_of_mul_le_mul_right _ hr.pos
    have hz := Nat.mul_le_mul (Balance.code_lower hM) (lt_shift r).le
    linarith only [hx',hz]
  rw [mul_assoc 10,mul_left_comm 10] at hx hy
  obtain ⟨L,hL,h₁,h₂⟩ := offset hx hy (by omega)
  rw [append_prime hM hr hMr] at h₂
  have hr' : shift r ∣ 10*shift q := by
    have hw : (Nat.digits 10 r).length ≤ (Nat.digits 10 q).length :=
      (Nat.digits_length_le_iff (b:=10) (by decide) r).mpr (hrq.trans (lt_shift q))
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 10 hw) _
  exact (lower hu (Balance.code_lower hm) hy'' (by omega) (lt_shift r) hr' hL
    (by omega) h₂ hy).2

end DecimalFixedPoint.Shared
