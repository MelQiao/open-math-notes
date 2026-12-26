import SparseFold

/-! # A quadratic range for powers of ten in three-term multiples -/

namespace DecimalFixedPoint.SparseDigits

variable {A B D q v i j k a b c : ℕ}

private theorem small (hA : A=37 ∨ A=74) (hB : B≤2391) (hD : 45*v+15≤D)
    (he : B*q=A*10^D+1) : 27*10^(2*D/3)*A^(8*v)<q := by
  have ha : 0<A := by omega
  have h : A^(8*v) ≤ 10^(15*v) := by
    rw [pow_mul,pow_mul]
    apply Nat.pow_le_pow_left
    rcases hA with rfl|rfl <;> decide +kernel
  suffices h₀ : B*(27*10^(2*D/3)*A^(8*v)) < B*q from Nat.lt_of_mul_lt_mul_left h₀
  calc
    _ = (B*27)*(10^(2*D/3)*A^(8*v)) := by ring
    _ ≤ 10^5*(10^(2*D/3)*10^(15*v)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ h)
    _ ≤ 10^D := by
      rw [←pow_add,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ < _ := he.symm ▸ (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ ha))

theorem rounded (hA : A=37 ∨ A=74) (hB : B≤2391) (hD : 45*v+15≤D)
    (he : B*q=A*10^D+1)
    (ha : 0<a) (ha' : a<10) (hb : 0<b) (hb' : b<10) (hc : 0<c) (hc' : c<10)
    (hi : i+D≤D*(8*v)) (hj : j+D≤D*(8*v)) (hk : k+D≤D*(8*v))
    (hp : q ∣ a*10^i+b*10^j+c*10^k) :
    canonical A D (a*10^i+b*10^j+c*10^k) := by
  have hd : q ∣ A*10^D+1 := he ▸ dvd_mul_left _ _
  exact trinomial hA (by omega) hd (small hA hB hD he) ha ha' hb hb' hc hc' hi hj hk hp

set_option exponentiation.threshold 103000 in
theorem fixed_bound (hA : A=37 ∨ A=74) (hB : 1≤B) (hB' : B≤2391)
    (hq : 10^102221≤q) (he : B*q=A*10^D+1)
    (ha : 0<a) (ha' : a<10) (hb : 0<b) (hb' : b<10) (hc : 0<c) (hc' : c<10)
    (hi : i≤1857000000) (hj : j≤1857000000) (hk : k≤1857000000)
    (hp : q ∣ a*10^i+b*10^j+c*10^k) :
    canonical A D (a*10^i+b*10^j+c*10^k) := by
  have hd : 102220≤D := by
    have h₀ : 10^102221 < 10^(2+D) := by
      apply lt_of_le_of_lt (hq.trans (Nat.le_mul_of_pos_left _ hB))
      rw [he,pow_add]
      have h₁ := Nat.mul_le_mul_right (10^D) (show A≤74 by omega)
      have h₂ := Nat.one_le_pow D 10 (by decide)
      omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp h₀
    omega
  exact rounded (v:=2271) hA hB' (by omega) he ha ha' hb hb' hc hc' (by omega)
    (by omega) (by omega) hp

end DecimalFixedPoint.SparseDigits
