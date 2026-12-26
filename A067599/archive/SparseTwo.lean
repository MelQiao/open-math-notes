import SparseBound

/-! # A two-digit multiple cannot be one of the three-digit exceptions -/

namespace DecimalFixedPoint.SparseDigits

variable {q A B D a b i : ℕ}

private theorem not_canonical (hD : 0<D)
    (ha : 0<a) (ha' : a<10) (hb : 0<b) (hb' : b<10) (hi : 0 < i)
    (h : canonical A D (a*10^i+b)) : False := by
  obtain ⟨c,z,hc,he⟩ := h
  unfold allowed at hc
  have hz : z=0 := by
    by_contra! h
    have ht : 10 ∣ a*10^i+b := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 10 h) _) _
    have := (Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_right (dvd_pow_self 10 hi.ne') a)).mp ht
    omega
  rw [hz,pow_zero,mul_one,mul_add,mul_one,←mul_assoc] at he
  have h₁ := dvd_mul_of_dvd_right (dvd_pow_self 10 hi.ne') a
  have h₂ := dvd_mul_of_dvd_right (dvd_pow_self 10 hD.ne') (c*A)
  have he' : b=c := by omega
  rw [he'] at he
  have hd : 37 ∣ a*10^i := by
    rw [Nat.add_right_cancel he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega : 37 ∣ A) _) _
  have hp : Nat.Prime 37 := by decide
  rcases hp.dvd_mul.mp hd with h₃|h₃
  · omega
  have := hp.dvd_of_dvd_pow h₃
  omega

set_option exponentiation.threshold 103000 in
theorem no_two (hA : A=37 ∨ A=74) (hB : 1≤B) (hB' : B≤2391) (hD : 0<D)
    (hq : 10^102221 ≤ q) (he : B*q=A*10^D+1)
    (ha : 0<a) (ha' : a<10) (hb : 0<b) (hb' : b<10)
    (hi : 0 < i) (hi' : i≤1857000000) (hd : q ∣ a*10^i+b) : False := by
  by_cases h : 2 ≤ b
  · rw [show a*10^i+b=a*10^i+1*10^0+(b-1)*10^0 by simp;omega] at hd
    have hf := fixed_bound hA hB hB' hq he ha ha' (by decide) (by decide)
      (by omega) (by omega) hi' (by decide) (by decide) hd
    rw [show a*10^i+1*10^0+(b-1)*10^0=a*10^i+b by simp;omega] at hf
    exact not_canonical hD ha ha' hb hb' hi hf
  by_cases h' : 2 ≤ a
  · have hs : a*10^i+b=1*10^i+(a-1)*10^i+b*10^0 := by
      rw [← add_mul,show 1+(a-1)=a by omega,pow_zero,mul_one]
    rw [hs] at hd
    have hf := fixed_bound hA hB hB' hq he (by decide) (by decide)
      (by omega) (by omega) hb hb' hi' hi' (by decide) hd
    rw [←hs] at hf
    exact not_canonical hD ha ha' hb hb' hi hf
  rw [show a=1 by omega,show b=1 by omega] at hd
  have hd' : q ∣ 2*10^i+1*10^0+1*10^0 := by
    rw [show 2*10^i+1*10^0+1*10^0=(1*10^i+1)*2 by ring]
    exact dvd_mul_of_dvd_left hd 2
  have hf := fixed_bound hA hB hB' hq he (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hi' (by decide) (by decide) hd'
  rw [show 2*10^i+1*10^0+1*10^0=2*10^i+2 by ring] at hf
  exact not_canonical hD (by decide) (by decide) (by decide) (by decide) hi hf

end DecimalFixedPoint.SparseDigits
