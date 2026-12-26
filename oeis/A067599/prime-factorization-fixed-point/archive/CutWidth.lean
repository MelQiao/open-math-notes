import CutInterior

/-! # How long a prime inside a prefix of given period can be -/

namespace DecimalFixedPoint.Progression

open OeisA67599

variable {h i s p D b c V H m d y z : ℕ}

private theorem nearest (h : ℕ) (hi : 0 < i) :
    ∃ s y z, s*i+y=h+z ∧ 2*y ≤ i ∧ 2*z ≤ i := by
  have he := Nat.mod_add_div h i
  have hl := Nat.mod_lt h hi
  by_cases ht : 2*(h%i) ≤ i
  · exact ⟨h/i,h%i,0,by rw [mul_comm];omega,ht,by omega⟩
  exact ⟨h/i+1,0,i-h%i,by rw [add_mul,one_mul,mul_comm (h/i)];omega,by omega,by omega⟩

private theorem short_multiple (hp : p ∣ 10^h+D) (hb : V*p+c=b*10^i)
    (he : s*i+y=h+z) : p ∣ c^s*10^y+D*b^s*10^z := by
  have hm : c ≡ b*10^i [MOD p] := by rw [← hb];simp [Nat.ModEq]
  have hn := ((hm.pow s).mul_right (10^y)).add_right (D*b^s*10^z)
  rw [mul_pow,← pow_mul,Nat.mul_comm i s,mul_assoc (b^s),← pow_add,he,pow_add] at hn
  have he' : b^s*(10^h*10^z)+D*b^s*10^z=b^s*10^z*(10^h+D) := by ring
  rw [he'] at hn
  exact Nat.modEq_zero_iff_dvd.mp (hn.trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hp _)))

private theorem width_bound (hp : p ∣ 10^h+D) (hi : 0 < i) (hl : 10^i≤10*p)
    (hc : 0<c) (hb : V*p+c=b*10^i) (hb' : b≤V) (hc' : c≤V)
    (hd : D+1=10*V) (hv : V≤10^H) : i^2≤(4+3*H)*i+2*H*h := by
  obtain ⟨s,y,z,he,hy,hz⟩ := nearest h hi
  have hm := Nat.le_of_dvd (by positivity) (short_multiple hp hb he)
  let r := max y z
  have hy' := Nat.mul_le_mul (Nat.pow_le_pow_left hc' s)
    (Nat.pow_le_pow_right (by decide : 0<10) (show y≤r from le_max_left _ _))
  have hz' := Nat.mul_le_mul (Nat.pow_le_pow_left hb' s)
    (Nat.pow_le_pow_right (by decide : 0<10) (show z≤r from le_max_right _ _))
  have hs : p≤10*V^(s+1)*10^r := by
    calc
      p ≤ _ := hm
      _ ≤ V^s*10^r+D*(V^s*10^r) :=
        Nat.add_le_add hy' (by rw [mul_assoc];exact Nat.mul_le_mul_left D hz')
      _ = (D+1)*(V^s*10^r) := by ring
      _ = _ := by rw [hd,pow_succ];ring
  have ha : i≤2+H*(s+1)+r := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<10)).mp
    apply hl.trans
    apply (Nat.mul_le_mul_left 10 hs).trans
    rw [pow_add 10 _ r,pow_add 10 2,pow_mul]
    have h₁ := Nat.mul_le_mul_right (10^r) (Nat.mul_le_mul_left (10^2)
      (Nat.pow_le_pow_left hv (s+1)))
    rw [show 10*(10*V^(s+1)*10^r)=10^2*V^(s+1)*10^r by ring]
    exact h₁
  have hr : 2*r ≤ i := by unfold r;omega
  have ht : 2*(s*i)≤2*h+i := by omega
  have hx := Nat.mul_le_mul_left H ht
  have hx' := Nat.mul_le_mul_right i (show 2*i≤4+2*H*(s+1)+i by
    rw [mul_assoc 2 H];omega)
  nlinarith only [hx,hx']

/-- If V=(10^h−1)/(m−10) has H digits, each prime in m obeys this bound. -/
theorem cut_width (hd : fits m d) (hb : 10*a m < m-10) (hh : 0<h)
    (hv : (m-10)*V+1=10^h) (hv' : V≤10^H) (hp : p ∈ m.primeFactors) :
    let i := (Nat.digits 10 p).length
    i^2≤(4+3*H)*i+2*H*h := by
  have hm : 10 ≤ m := by omega
  have hV : 0<V := by
    have ht := Nat.pow_le_pow_right (by decide : 0<10) hh
    by_contra! h
    rw [show V=0 by omega,mul_zero] at hv
    norm_num at ht
    omega
  have h₁ : 10^h+(10*V-1)=m*V := by
    rw [← hv,Nat.sub_mul]
    have := Nat.mul_le_mul_right V hm
    omega
  obtain ⟨b,c,_,hc,hb',hc',he⟩ := all_blocks hd hb hh hv hp
  have ht := (Nat.prime_of_mem_primeFactors hp).pos
  have hi : 0 < (Nat.digits 10 p).length := by
    by_contra! hi
    have hl := lt_shift p
    rw [shift,show (Nat.digits 10 p).length=0 by omega,pow_zero] at hl
    omega
  have hp' : p ∣ 10^h+(10*V-1) := by
    rw [h₁]
    exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) V
  exact width_bound hp' hi (shift_le ht) hc he hb' hc' (by omega) hv'

end DecimalFixedPoint.Progression
