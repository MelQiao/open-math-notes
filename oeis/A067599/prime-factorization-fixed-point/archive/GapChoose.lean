import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.Positivity

/-! # Detecting a binomial coefficient modulo a prime power -/

namespace DecimalFixedPoint.Gap

variable {p n N e k : ℕ} [hp : Fact p.Prime]

private theorem remove (x : ℕ) (hx : 0 < x) :
    (p * x - 1) % p = p - 1 ∧ (p * x - 1) / p = x - 1 := by
  have h := hp.out.pos
  have he : p * x - 1 = (p - 1) + p * (x - 1) := by
    rw [Nat.mul_sub, mul_one]
    have hm : p ≤ p * x := Nat.le_mul_of_pos_right _ hx
    omega
  rw [he,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ h,
    Nat.mod_eq_of_lt (show p - 1 < p by omega), Nat.div_eq_of_lt (show p - 1 < p by omega)]
  simp

theorem last_digit (hn : 0 < n) (hd : p^e ∣ n) :
    (n - 1).choose (p^e - 1) ≡ 1 [MOD p] := by
  induction e generalizing n with
  | zero => simp; exact Nat.ModEq.refl _
  | succ e ih =>
    rw [pow_succ'] at hd ⊢
    obtain ⟨u,hu⟩ := hd
    rw [mul_assoc] at hu
    have hx : 0 < p^e * u := Nat.pos_of_mul_pos_left (hu ▸ hn : 0 < p * (p^e * u))
    have hy : 0 < p^e := pow_pos hp.out.pos e
    rw [hu]
    refine Nat.ModEq.trans Choose.choose_modEq_choose_mod_mul_choose_div_nat ?_
    rw [(remove _ hx).1,(remove _ hy).1,(remove _ hx).2,(remove _ hy).2,
      Nat.choose_self,one_mul]
    exact ih hx (dvd_mul_right ..)

theorem force_power (hk : 0 < k) (hn : 0 < n)
    (h : ∀ j, 0 < j → j ≤ p^e → p^k ∣ n.choose j) : p^(k+e) ∣ n := by
  have aux (r : ℕ) (hd : p^r ∣ n) (hm : p^k ∣ n.choose (p^r)) :
      p^(k+r) ∣ n := by
    have hp' : 0 < p^r := pow_pos hp.out.pos _
    have hc : ¬p ∣ (n-1).choose (p^r-1) := by
      rw [(last_digit hn hd).dvd_iff (dvd_refl p)]
      exact hp.out.not_dvd_one
    apply ((hp.out.coprime_iff_not_dvd.mpr hc).pow_left (k+r)).dvd_of_dvd_mul_right
    have he := Nat.add_one_mul_choose_eq (n-1) (p^r-1)
    rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel hp'] at he
    rw [pow_add, he]
    exact Nat.mul_dvd_mul hm (dvd_refl _)
  induction e with
  | zero => exact aux 0 (by simp) (h _ (pow_pos hp.out.pos 0) le_rfl)
  | succ e ih =>
    have hl := Nat.pow_le_pow_right hp.out.pos (Nat.le_succ e)
    have hv := ih fun j hj hje => h j hj (hje.trans hl)
    exact aux _ (dvd_trans (pow_dvd_pow _ (show e+1 ≤ k+e by omega)) hv)
      (h _ (pow_pos hp.out.pos _) le_rfl)



def depth (p k N : ℕ) := max 1 (N / p^(k-1))

theorem depth_le (p k : ℕ) (hN : 0 < N) : depth p k N ≤ N :=
  max_le hN (Nat.div_le_self ..)

theorem detect {s r : ℕ} (hk : 0 < k) (hr : r < s) (hs : s ≤ N) :
    ∃ j, 0 < j ∧ j ≤ depth p k N ∧
      ¬p^k ∣ (s + r * (p^k * N.factorial - 1)).choose j := by
  by_contra! h
  let e := Nat.log p (depth p k N)
  have hN := Nat.lt_of_le_of_lt (Nat.zero_le r) (hr.trans_le hs)
  have hd : 0 < depth p k N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have he : p^e ≤ depth p k N := Nat.pow_log_le_self _ hd.ne'
  have hm : p^(k+e) ∣ (s + r * (p^k * N.factorial - 1)) :=
    force_power hk (by omega) fun _ hj hje => h _ hj (hje.trans he)
  have hf : p^e ∣ N.factorial := Nat.dvd_factorial (pow_pos hp.out.pos _)
    (he.trans (depth_le p k hN))
  have hp0 : 0 < p^k * N.factorial := Nat.mul_pos (pow_pos hp.out.pos _) (Nat.factorial_pos N)
  have hh : p^(k+e) ∣ s-r := by
    rw [show s + r * (p^k * N.factorial - 1) = s-r + r*(p^k*N.factorial) from by
      rw [Nat.mul_sub,mul_one]
      have := Nat.le_mul_of_pos_right r hp0
      omega] at hm
    apply (Nat.dvd_add_left ?_).mp hm
    rw [pow_add]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left _ hf) _
  have hn : N < p^(k+e) := by
    rw [show k+e = e+1+(k-1) by omega,pow_add]
    apply (Nat.div_lt_iff_lt_mul (pow_pos hp.out.pos _)).mp
    exact Nat.lt_of_le_of_lt (le_max_right ..) (Nat.lt_pow_succ_log_self hp.out.one_lt _)
  exact hn.not_ge ((Nat.le_of_dvd (by omega) hh).trans (by omega))

end DecimalFixedPoint.Gap

