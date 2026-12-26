import SharedConic
import LastStrip

/-! # Size bounds that hold before the last two single prime factors -/

namespace DecimalFixedPoint.Shared

open OeisA67599

variable {M N r s q z k : ℕ}

theorem last_two_bounds (hM : 2 ≤ M) (hr : r.Prime) (hq : q.Prime)
    (hMr : ∀ p ∈ M.primeFactors, p < r) (hrq : r < q)
    (he : a (M*r*q) = M*r*q) :
    31 ≤ a M ∧ 100*(a M+1) < M ∧ M ≤ 20000*a M ∧
    10*a (M*r)+10 < M*r ∧ (∀ p ∈ (M*r).primeFactors, p < q) ∧
    (M*r-10)*q = 10*a (M*r)*shift q+1 := by
  have hmax : ∀ p ∈ (M*r).primeFactors, p < q := by
    rw [Nat.primeFactors_mul (by omega : M ≠ 0) hr.ne_zero,hr.primeFactors]
    intro p hp
    rcases Finset.mem_union.mp hp with ha|ha
    · exact (hMr p ha).trans hrq
    rwa [Finset.mem_singleton.mp ha]
  have h := (last_prime_iff (hM.trans (Nat.le_mul_of_pos_right M hr.pos)) hq hmax).mp he
  obtain ⟨hl,hu⟩ := prefix_range hq h
  have ho : ¬2 ∣ M := by
    intro ho
    have h₂ : 2 ∣ M*r := dvd_mul_of_dvd_left ho r
    have h₃ : 2 ∣ (M*r-10)*q := dvd_mul_of_dvd_left (by omega) q
    rw [h, mul_assoc] at h₃
    omega
  have ha : 31 ≤ a M := by
    have ht := Affine.strip_zeros (i:=2) hM ho (dvd_mul_right 100 (a M))
    norm_num at ht
    omega
  refine ⟨ha,?_,?_,hl,hmax,h⟩
  · rw [append_prime hM hr hMr] at hl
    apply Nat.lt_of_mul_lt_mul_right (a:=r)
    linarith only [hl,Nat.mul_le_mul_left (a M) (lt_shift r).le]
  · rw [append_prime hM hr hMr] at hu
    apply Nat.le_of_mul_le_mul_right _ hr.pos
    linarith only [hu,hr.pos,Nat.mul_le_mul_left (a M) (shift_le hr.pos),
      Nat.mul_le_mul_right r ha]

variable {T : ℕ}

/-- The smaller prefix gives a second factor of its place value. -/
theorem scale_lower (hM : 2 ≤ M) (hN : 2 ≤ N) (hr : r.Prime) (hs : s.Prime)
    (hq : q.Prime) (hMr : ∀ p ∈ M.primeFactors, p < r) (hrq : r < q)
    (hmax : ∀ p ∈ (N*s).primeFactors, p < q) (hlt : N*s < M*r)
    (he : a (M*r*q) = M*r*q) (he' : a (N*s*q) = N*s*q)
    (hn : 10*a (N*s)+10 < N*s) (hT : 10*shift q = T*shift s) :
    T ≤ (M*N)^2*shift s := by
  have h := direct hM (hN.trans (Nat.le_mul_of_pos_right N hs.pos))
    hr hq hMr hrq hmax hlt he he'
  rw [hT] at h
  have h₁ : a (N*s)+1 ≤ N*s := by omega
  have h₂ : N*s ≤ N*shift s := Nat.mul_le_mul_left N (lt_shift s).le
  have h₃ : 1+a (N*s)*(N*s-10) ≤ (N*shift s)^2 := by
    calc
      _ ≤ (a (N*s)+1)*(N*s) := by
        linarith only [h₁,Nat.mul_le_mul_left (a (N*s)) (Nat.sub_le (N*s) 10)]
      _ ≤ (N*shift s)^2 := by rw [sq];exact Nat.mul_le_mul (h₁.trans h₂) h₂
  apply Nat.le_of_mul_le_mul_right _ (shift_pos s)
  exact h.le.trans ((Nat.mul_le_mul_left _ h₃).trans (by ring_nf; exact le_rfl))

/-- Equal shortened prefixes force the shorter place value to divide M*k. -/
theorem same_short (hc : Collision M M (a M) (a M) r s q
    (shift r) (shift s) (10*shift q) k z T)
    (hlt : M*s < M*r) (hs : (M*s-10)*q = 10*a (M*s)*shift q+1) :
    shift s ≤ (M*M)^2 := by
  obtain ⟨hk,hz,hT,hm,hr,ha,_⟩ := hc
  have hsr : s < r := Nat.lt_of_mul_lt_mul_left hlt
  have hv : shift s ∣ shift r := Nat.pow_dvd_pow 10
    ((Nat.digits_length_le_iff (b:=10) (by decide) s).mpr (hsr.trans (lt_shift r)))
  have hy : shift s ∣ 10*shift q := ⟨T,by rw [mul_comm (shift s)];exact hT⟩
  have hq : Nat.Coprime (shift s) q := by
    apply Nat.Coprime.coprime_dvd_left hy
    apply Nat.Coprime.coprime_dvd_right (dvd_mul_left q (M*s-10))
    rw [hs,add_comm,mul_assoc 10,mul_left_comm 10]
    exact (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_one_right _)
  have hb : M*k*q+M*a M*shift s=M*a M*shift r+10*k*(10*shift q) := by
    linarith only [hr,congrArg (M*·) ha]
  have hd : shift s ∣ M*k*q := by
    apply (Nat.dvd_add_left (dvd_mul_left (shift s) (M*a M))).mp
    rw [hb]
    exact dvd_add (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right hy _)
  have pm : 0 < M := by omega
  have hpos := shift_pos q
  have pz : 0 < z := by by_contra! h;rw [show z=0 by omega,zero_mul] at hz;omega
  have hkm : k ≤ M := by
    linarith only [hm,Nat.le_mul_of_pos_right (10*k) pz]
  calc
    _ ≤ M*k := Nat.le_of_dvd (by positivity) (hq.dvd_of_dvd_mul_right hd)
    _ ≤ M*M := Nat.mul_le_mul_left _ hkm
    _ ≤ (M*M)^2 := Nat.le_self_pow (by decide) _

end DecimalFixedPoint.Shared
