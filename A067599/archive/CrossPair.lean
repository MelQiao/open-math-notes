import CrossDigits

/-! # Isolation of a large divisor from the two prime-pair families -/

namespace DecimalFixedPoint.Diamond

variable {A C D E B q : ℕ}

private theorem prime_factor (hc : C = 37 ∨ C = 74) (E v r : ℕ)
    (he : C*10^E=v^r) : r ≤ 1 := by
  have hv : 0 < C := by omega
  have h₁ : C.factorization 37=1 := by rcases hc with rfl|rfl <;> decide +kernel
  have h₂ : Nat.factorization 10 37=0 := by decide +kernel
  have h := congrArg (fun n : ℕ => n.factorization 37) he
  simp only [Nat.factorization_mul hv.ne' (by positivity : (10:ℕ)^E ≠ 0), Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,h₁,h₂,smul_eq_mul,mul_zero,add_zero] at h
  exact Nat.le_of_dvd (by decide) ⟨_,h⟩

set_option exponentiation.threshold 103000 in
private theorem apart (ha : A = 37 ∨ A = 74) (hc : C = 37 ∨ C = 74)
    (hD : 0 < D) (hle : D ≤ E) (hu : E < 2612232100)
    (hd : q ∣ A*10^D+1) (he : q ∣ C*10^E+1) (hq : 10^102221 ≤ q) :
    A*10^D = C*10^E := by
  have hc' : 0 < C := by omega
  have hv : C ≤ 74 := by omega
  by_contra h
  have hb : q ≤ 75*10^102219 := by
    by_cases ht : 102220 ≤ E
    · have hw := separate (w:=2) (t:=25555) (z:=0) (by omega) hc' hD
        (by norm_num;omega) (by norm_num;omega) hd he hle ht hu (prime_factor hc E) h
      exact hw.trans (Nat.mul_le_mul_right _ (by decide))
    apply (Nat.le_of_dvd (by positivity) he).trans
    rw [show 75=74+1 by rfl,add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul hv (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.one_le_pow _ _ (by decide))
  apply (not_lt_of_ge (hq.trans hb))
  rw [show 102221=2+102219 by rfl,pow_add]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)

set_option exponentiation.threshold 103000 in
theorem isolate (ha : A = 37 ∨ A = 74) (hc : C = 37 ∨ C = 74)
    (hb : B ≤ 2391) (hD : 0 < D) (hE : 0 < E) (hu : E ≤ 2600000001)
    (hd : B*q=A*10^D+1) (he : q ∣ C*10^E+1) (hq : 10^102221 ≤ q) :
    A=C ∧ D=E := by
  have hd' : q ∣ A*10^D+1 := hd ▸ dvd_mul_left _ _
  have hc' : 0 < C := by omega
  have hq' : q ≤ C*10^E+1 := Nat.le_of_dvd (by positivity) he
  have hv : D < 2612232100 := by
    have hd'' : 10^D < 10^(6+E) := by
      rw [pow_add]
      have hx := Nat.mul_le_mul (by omega : C ≤ 74) (le_refl (10^E))
      have hy := Nat.mul_le_mul hb hq'
      have hz := Nat.le_mul_of_pos_left (10^D) (by omega : 0 < A)
      linarith only [hx,hy,hz,hd, Nat.one_le_pow E 10 (by decide)]
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hd''
    omega
  have eq : A*10^D=C*10^E := by
    rcases le_total D E with h|h
    · exact apart ha hc hD h (by omega) hd' he hq
    exact (apart hc ha hE h hv he hd' hq).symm
  have step {x y a b : ℕ} (hx : 37 ≤ a) (hy : b ≤ 74)
      (heq : a*10^x=b*10^y) : x ≤ y := by
    by_contra! h
    have ht := Nat.mul_le_mul hx (Nat.pow_le_pow_right (by decide : 0 < 10) h)
    rw [pow_succ] at ht
    linarith only [ht,heq,Nat.mul_le_mul_right (10^y) hy,show 0 < 10^y by positivity]
  have h₀ := le_antisymm (step (by omega) (by omega) eq) (step (by omega) (by omega) eq.symm)
  rw [h₀] at eq
  exact ⟨Nat.eq_of_mul_eq_mul_right (by positivity) eq,h₀⟩

end DecimalFixedPoint.Diamond
