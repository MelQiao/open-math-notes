import JointRow

/-! # One changed prime coordinate has few possible conflicts -/

namespace DecimalFixedPoint.Progression

variable {a b G L r s t p : ℕ}

private theorem short_parameter (hb : b ≤ a)
    (hr : L < a*r+b) (hs : a*s+b ≤ 2*L) : s ≤ 2*r := by
  by_contra! h
  have hw := Nat.mul_le_mul_left a (show 2*r+1 ≤ s by omega)
  rw [Nat.mul_add,mul_one,mul_left_comm a 2] at hw
  omega

/-- The condition on p is supplied by a prime factor t of the order. -/
theorem conflict_range (hb : b ≤ a) (hr : L < a*r+b) (hs : a*s+b ≤ 2*L)
    (ht : L < a*t+b) (hp : t < p) : s-r < p := by
  have h1 := short_parameter hb hr hs
  have h2 := short_parameter hb ht hs
  omega

/-- The changing exponent is common modulo p, so a single T works
for both tests. Integrality of either quotient is unnecessary here. -/
theorem unique_conflict {l u c T : ℕ}
    (hb : b ≤ a) (hr : L < a*r+b) (hs : a*s+b ≤ 2*L) (ht : L < a*t+b)
    (hp : t < p) (ha : p.Coprime a) (hT : p.Coprime (10*T))
    (hl : G*l = a*r+b) (hu : G*u = a*s+b) (hru : r < s)
    (hx : p ∣ (c+10*l)*T+1) (hy : p ∣ (c+10*u)*T+1) : False := by
  have h₁ : p ∣ a*(s-r)*(10*T) := by
    have hw : G*((c+10*l)*T+1)+a*(s-r)*(10*T) = G*((c+10*u)*T+1) := by
      have he : a*(s-r)+G*l = G*u := by
        rw [hl,hu,Nat.mul_sub]
        have := Nat.mul_le_mul_left a hru.le
        omega
      linear_combination (10*T) * he
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hx G)).mpr
      (hw.symm ▸ dvd_mul_of_dvd_right hy G)
  have h₂ := ha.dvd_of_dvd_mul_left (hT.dvd_of_dvd_mul_right h₁)
  exact (conflict_range hb hr hs ht hp).not_ge (Nat.le_of_dvd (by omega) h₂)

end DecimalFixedPoint.Progression
