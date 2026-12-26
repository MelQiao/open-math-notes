import FewCover

/-! # Eliminating a dilation from a pair of hits -/

namespace DecimalFixedPoint.Span

open Rays

variable {s : Series} {t i k w f : ℕ}

def anchorBase (s : Series) (t : ℕ) := s.c * 10^(s.d+s.step*t)

private theorem neg_one_sq {z b : ℕ} (h : b ∣ z+1) : z^2 ≡ 1 [MOD b] := by
  have he := Nat.modEq_zero_iff_dvd.mpr h
  have hm := he.mul_right z
  rw [add_mul,one_mul,zero_mul,← pow_two] at hm
  exact Nat.ModEq.add_right_cancel' z (hm.trans (by rw [add_comm]; exact he.symm : 0 ≡ 1+z [MOD b]))

/-- An arbitrary common factor, with all its prime powers, is bounded
by a quantity depending on the gap and the anchor alone. -/
theorem stride_eliminate (hint : ∀ j, s.b ∣ s.num j)
    (hf : f ∣ s.term (t+w*i)) (hg : f ∣ s.term (t+w*(i+k))) :
    anchorBase s t ^ (2*k) ≡ 1 [MOD s.b*f] := by
  have h1 := (Nat.dvd_div_iff_mul_dvd (hint _)).mp hf
  have h2 := (Nat.dvd_div_iff_mul_dvd (hint _)).mp hg
  rw [mul_add,← add_assoc] at h2
  have he := extract h1 h2
  have hz : (anchorBase s t * 10^(s.step*(w*i)))^2 ≡ 1 [MOD s.b*f] := by
    apply neg_one_sq
    rwa [anchorBase,mul_assoc s.c,← pow_add,add_assoc s.d,← mul_add]
  have hv := hz.pow k
  rw [← pow_mul,mul_pow,one_pow] at hv
  have hm : (10^(s.step*(w*i)))^(2*k) ≡ 1 [MOD s.b*f] := by
    rw [← pow_mul,show s.step*(w*i)*(2*k)=s.step*(w*k)*(2*i) by ring,pow_mul]
    simpa only [one_pow] using he.pow (2*i)
  have h := hm.mul_left (anchorBase s t ^ (2*k))
  rw [mul_one] at h
  exact h.symm.trans hv

theorem stride_cycle_bound (hint : ∀ j, s.b ∣ s.num j) (hd : 0 < s.d)
    (hA : 1 < anchorBase s t) (hk : 0 < k)
    (hx : hits s f (t+w*i)) (hy : hits s f (t+w*(i+k))) :
    cycle s f < anchorBase s t ^ (2*k) ∧ cycle s f ∣ w*k := by
  have he := stride_eliminate hint hx.2 hy.2
  have hp : 1 < anchorBase s t ^ (2*k) := one_lt_pow₀ hA (by omega)
  have hb := (Nat.modEq_iff_dvd' hp.le).mp he.symm
  have hf := (dvd_mul_left _ _).trans hb
  obtain ⟨j,hj,hjf,hfj⟩ := repeat_le hint hd hx.2 (by have := hx.1;omega)
  have hm := cycles.mpr (extract ((Nat.dvd_div_iff_mul_dvd (hint _)).mp hx.2)
    ((Nat.dvd_div_iff_mul_dvd (hint _)).mp hfj))
  refine ⟨?_,?_⟩
  · have := Nat.le_of_dvd hj hm
    have := Nat.le_of_dvd (by omega : 0 < anchorBase s t ^ (2*k)-1) hf
    omega
  · rw [mul_add,← add_assoc] at hy
    exact cycles.mpr (extract ((Nat.dvd_div_iff_mul_dvd (hint _)).mp hx.2)
      ((Nat.dvd_div_iff_mul_dvd (hint _)).mp hy.2))

end DecimalFixedPoint.Span
