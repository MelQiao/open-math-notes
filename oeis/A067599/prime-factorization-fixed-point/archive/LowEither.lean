import LowPower

/-! # Two bounds for negative offsets, including arbitrary repeated exponents -/

namespace DecimalFixedPoint.CodeNorm

open OeisA67599 Weight

theorem elementary {n : ℕ} (hn : 1 ≤ n) : a n+1 ≤ 2500000*n^2 := by
  by_cases he : n=1
  · subst n; decide
  have hn' : 2 ≤ n := by omega
  have h₀ (p : ℕ) (hp : p ∈ n.primeFactors) :
      width n p * bot 2 p ≤ (p^n.factorization p)^2 * top 2 p := by
    have h := Nat.prime_of_mem_primeFactors hp
    have ht := exponent_pos hn' hp
    by_cases hw : n.factorization p=1
    · rw [width,hw,pow_one,shift_digit (by decide : 0<1) (by decide),mul_comm _ 10]
      exact leading (.inl rfl) h
    exact (frequent (.inl rfl) h (show 2≤n.factorization p by omega)).trans
      (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))
  have h := Finset.prod_le_prod' (s:=n.primeFactors) h₀
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_pow,
    ← Nat.prod_primeFactors_pow_factorization (by omega : n≠0)] at h
  apply Nat.le_of_mul_le_mul_right _ (Finset.prod_pos (s:=n.primeFactors) (fun p _ => bot_pos 2 p))
  have ht := Weight.allowance (.inl rfl) n.primeFactors
  rw [budget,if_pos rfl] at ht
  exact (Nat.mul_le_mul_right _ (below hn')).trans
    (h.trans ((Nat.mul_le_mul_left _ ht).trans (le_of_eq (by rw [mul_left_comm,mul_assoc]))))

end DecimalFixedPoint.CodeNorm

namespace DecimalFixedPoint.LowLast

open OeisA67599

variable {M p q v e u b c L : ℕ}

theorem two_cases (hm : 1≤M) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hv : 1≤v) (he : 1≤e) (hmax : ∀ z ∈ M.primeFactors, z < p)
    (ha : a (M*p^v*q^e)=M*p^v*q^e)
    (hbp : 0<b) (hcp : 0<c) (hb : b ≤ L) (hc : c ≤ L) (hu : u ≤ L)
    (hw : c*q+b=u*shift q) :
    shift q ≤ (M+32)^2*L^3 ∨ M*shift q ≤ 10^8*b*(a M+1)^2+M*c := by
  have hm' : 2 ≤ M*p^v := hp.two_le.trans ((Nat.le_self_pow (by omega : v≠0) p).trans
    (Nat.le_mul_of_pos_left _ hm))
  have hmax' (z : ℕ) (hz : z ∈ (M*p^v).primeFactors) : z < q := by
    have h := Nat.prime_of_mem_primeFactors hz
    rcases h.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hz) with hd|hd
    · exact (hmax _ (Nat.mem_primeFactors.mpr ⟨h,hd,by omega⟩)).trans hpq
    exact ((Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow hd)).trans_lt hpq
  by_cases he' : e=1
  · rw [he',pow_one] at ha
    have h₀ := append hm hp hv hmax
    by_cases hv' : v=1
    · rw [hv',pow_one] at ha hm' hmax' h₀
      rw [shift_digit (by decide : 0<1) (by decide)] at h₀
      exact .inl (quadratic hm' hq hpq hmax' h₀ ha hbp hcp hb hc hu hw)
    right
    have h₁ := (last_prime_iff hm' hq hmax').mp ha
    have ht := repeated_prefix hp (by omega : 2 ≤ v) h₀ (prefix_range hq h₁).2
    obtain ⟨K,hK,h₂,_,_⟩ := offset hm' hq hmax' ha hcp hw
    have hh : shift q ≤ b*(M*p^v)+c := by
      have := Nat.le_mul_of_pos_left (shift q) hK
      omega
    refine (Nat.mul_le_mul_left M hh).trans ?_
    rw [mul_add,mul_left_comm M b,mul_comm (10^8) b,mul_assoc b]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left b ht) _
  right
  have h := last_multiple hm hp hq hv (by omega : 2 ≤ e) hmax hmax' ha
  have h₁ := Nat.le_mul_of_pos_right (10^8) hbp
  have h₂ := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (a M+1)
  exact h.trans ((Nat.mul_le_mul ((by decide : 10^5 ≤ 10^8).trans h₁) h₂).trans
    (Nat.le_add_right _ _))

theorem either (hm : 1≤M) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hv : 1≤v) (he : 1≤e) (hmax : ∀ z ∈ M.primeFactors, z < p)
    (ha : a (M*p^v*q^e)=M*p^v*q^e)
    (hbp : 0<b) (hcp : 0<c) (hb : b ≤ L) (hc : c ≤ L) (hu : u ≤ L)
    (hw : c*q+b=u*shift q) :
    shift q ≤ (M+32)^2*L^3 ∨
    (shift q ≤ 10^162*b*M^2+c ∧ shift q ≤ 625*10^18*b*M^3+c) := by
  rcases two_cases hm hp hq hpq hv he hmax ha hbp hcp hb hc hu hw with h|h
  · exact .inl h
  right
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hm
    refine h.trans ?_
    rw [mul_add M]
    apply Nat.add_le_add_right
    exact (Nat.mul_le_mul_left _ (CodeNorm.bound hm)).trans (le_of_eq (by ring))
  apply Nat.le_of_mul_le_mul_left _ hm
  refine h.trans ?_
  rw [mul_add M]
  apply Nat.add_le_add_right
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (CodeNorm.elementary hm) 2)).trans
    (le_of_eq (by ring))

end DecimalFixedPoint.LowLast
