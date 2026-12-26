import CutPosition

/-! # Uniform bounds away from the one altered decimal position -/

namespace DecimalFixedPoint.Progression

open OeisA67599

variable {A m d h f u V k t x S M p : ℕ}

/-- The common divisor cannot be large compared with the encoding even when
the upper bound on m in terms of its encoding has not been assumed. -/
theorem cut_height (hd : fits m d) (hb : 10*a m < m-10) (hh : 0 < h)
    (hu : m-10=u*f) (hv : f*V+1=10^h) :
    f ≤ (V+1)*a m+1 := by
  obtain ⟨j,k,_,_,hk,_,he,he',_⟩ := period_cut hd hb hh hu hv
  have hd' : 10^(h-j) ∣ V*a m+k :=
    (Nat.dvd_add_iff_left (dvd_mul_left (10^(h-j)) V)).mpr (by
      rw [he']
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.sub_le h j)) k)
  have hl := Nat.le_of_dvd (by omega) hd'
  have h₀ := Nat.le_mul_of_pos_left ((V+1)*a m) hk
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [mul_add k,mul_one,← he]
  rw [add_mul,one_mul] at h₀
  rw [add_mul,one_mul]
  omega

/-- On the lower side use z=k, on the upper side use z=k+V*10^t.
At a position with x remaining digits it suffices to have z≤V or z<10^x. -/
theorem interior_block {z : ℕ} (hA : A=(M*shift p+p)*10^x+S) (hS : S<10^x)
    (hz : 0<z) (hx : z≤V ∨ z<10^x) (hd : shift p*10^x ∣ V*A+z) :
    ∃ a c, 0<a ∧ 0<c ∧ a≤V ∧ c≤V ∧ c*10^x=V*S+z ∧ V*p+c=a*shift p := by
  obtain ⟨a,c,ha,hc,_,he,he'⟩ := extract (E:=0) hA hS hz (by simpa using hd)
  rw [add_zero] at he'
  have hc' : c≤V := by
    have hm := Nat.mul_le_mul_left V (show S+1≤10^x from hS)
    rw [mul_add,mul_one] at hm
    by_contra! ht
    have h' := Nat.mul_le_mul_right (10^x) (show V+1≤c from ht)
    rw [add_mul,one_mul] at h'
    have : 0<10^x := by positivity
    omega
  refine ⟨a,c,ha,hc,?_,hc',he,he'⟩
  apply Nat.le_of_mul_le_mul_right _ (shift_pos p)
  have hm := Nat.mul_le_mul_left V (show p+1 ≤ shift p from lt_shift p)
  rw [mul_add,mul_one] at hm
  omega

theorem cut_interior (hA : A=(M*shift p+p)*10^x+S) (hS : S<10^x) (hk : 0<k)
    (he : V*A+k+V*10^t=k*10^h)
    (hb : (Nat.digits 10 p).length+x≤h)
    (hs : ((Nat.digits 10 p).length+x≤t ∧ k<10^x) ∨ k+V*10^t<10^x) :
    ∃ a c, 0<a ∧ 0<c ∧ a≤V ∧ c≤V ∧ c*10^x ≡ k [MOD V] ∧ V*p+c=a*shift p := by
  have hd : shift p*10^x ∣ V*A+k+V*10^t := by
    rw [he,shift,← pow_add]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ hb) k
  obtain ⟨z,hz,hx,hd',hm⟩ :
      ∃ z, 0<z ∧ z<10^x ∧ shift p*10^x ∣ V*A+z ∧ z ≡ k [MOD V] := by
    rcases hs with ⟨ht,hx⟩|hx
    · have hd' : shift p*10^x ∣ V*10^t := by
        rw [shift,← pow_add]
        exact dvd_mul_of_dvd_right (pow_dvd_pow _ ht) V
      exact ⟨k,hk,hx,(Nat.dvd_add_iff_left hd').mpr hd,Nat.ModEq.refl _⟩
    · exact ⟨k+V*10^t,by omega,hx,by rwa [← add_assoc],by simp [Nat.ModEq]⟩
  obtain ⟨a,c,ha,hc,ha',hc',he₁,he₂⟩ := interior_block hA hS hz (.inr hx) hd'
  exact ⟨a,c,ha,hc,ha',hc',by rw [he₁]; simpa [Nat.ModEq] using hm,he₂⟩

/-- In the full-period case there is no exceptional position inside the code. -/
theorem all_blocks (hd : fits m d) (hb : 10*a m < m-10) (hh : 0 < h)
    (hv : (m-10)*V+1=10^h) (hp : p ∈ m.primeFactors) :
    ∃ b c, 0<b ∧ 0<c ∧ b≤V ∧ c≤V ∧ V*p+c=b*shift p := by
  obtain ⟨j,k,_,_,hk,hk',he,he',_⟩ :=
    period_cut hd hb hh (one_mul (m-10)).symm hv
  obtain ⟨M,x,S,hS,hA⟩ := prime_position (by omega) hp
  have h₀ : p*10^x≤a m := by
    have h := Nat.mul_le_mul_right (10^x) (Nat.le_add_left p (M*shift p))
    omega
  have h₁ : a m<10^(h-j) := by
    have := Nat.le_mul_of_pos_left (m-10) hk
    omega
  have hs : shift p*10^x ∣ 10^(h-j) := by
    have hu := Nat.mul_le_mul_right (10^x) (shift_le (Nat.prime_of_mem_primeFactors hp).pos)
    rw [mul_assoc,shift,← pow_add] at hu
    have ht : 10^((Nat.digits 10 p).length+x)<10^(h-j+1) := by
      rw [pow_succ]
      omega
    rw [shift,← pow_add]
    exact pow_dvd_pow 10 (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right
      (by decide : 1<10)).mp ht))
  have he₀ : shift p*10^x ∣ V*a m+k := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hs V)).mpr
    rw [he']
    exact dvd_mul_of_dvd_right (dvd_trans hs (pow_dvd_pow _ (Nat.sub_le h j))) k
  obtain ⟨b,c,hb₀,hc₀,hb',hc',_,h⟩ := interior_block hA hS hk (.inl (by omega)) he₀
  exact ⟨b,c,hb₀,hc₀,hb',hc',h⟩

end DecimalFixedPoint.Progression

