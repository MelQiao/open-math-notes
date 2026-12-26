import PeriodCode

/-! # Digits of a prime on either side of the cut -/

namespace DecimalFixedPoint.Progression

variable {A M P X S V k E p x h t a c w : ℕ}

theorem extract (hA : A=(M*P+p)*X+S) (hS : S<X) (hk : 0<k)
    (hd : P*X ∣ V*A+k+E*X) :
    ∃ a c, 0<a ∧ 0<c ∧ c≤V+k ∧ c*X=V*S+k ∧ V*p+c+E=a*P := by
  have hx : 0<X := by omega
  have he : V*A+k+E*X= (V*M)*(P*X)+((V*p+E)*X+(V*S+k)) := by
    rw [hA]; ring
  rw [he] at hd
  have h := (Nat.dvd_add_iff_right (dvd_mul_left (P*X) (V*M))).mpr hd
  obtain ⟨c,hc⟩ := (Nat.dvd_add_iff_right (dvd_mul_left X (V*p+E))).mpr
    (dvd_trans (dvd_mul_left X P) h)
  rw [hc,mul_comm X c,← add_mul] at h
  obtain ⟨a,ha⟩ := (Nat.mul_dvd_mul_iff_right hx).mp h
  have hc₀ : 0<c := by
    by_contra! h₀
    rw [show c=0 by omega,mul_zero] at hc
    omega
  have ha₀ : 0<a := by
    by_contra! h₀
    rw [show a=0 by omega,mul_zero] at ha
    omega
  refine ⟨a,c,ha₀,hc₀,?_,by rw [mul_comm,← hc],?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hx
    have hh := Nat.mul_le_mul_left V hS.le
    have hh' := Nat.le_mul_of_pos_left k hx
    rw [mul_add,mul_comm X V]
    omega
  rw [mul_comm a]
  omega

theorem regular (hA : A=(M*shift p+p)*10^x+S) (hS : S<10^x) (hk : 0<k)
    (he : V*A+k+V*10^t=k*10^h)
    (hb : (Nat.digits 10 p).length+x≤h)
    (hs : (Nat.digits 10 p).length+x≤t ∨ t≤x) :
    ∃ a c, 0<a ∧ 0<c ∧ c≤2*V+k ∧ V*p+c=a*shift p := by
  have hd : shift p*10^x ∣ V*A+k+V*10^t := by
    rw [he,shift,← pow_add]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ hb) k
  have hh : ∃ z, 0<z ∧ z≤k+V*10^x ∧ shift p*10^x ∣ V*A+z := by
    rcases hs with h|h
    · have hd' : shift p*10^x ∣ V*10^t := by
        rw [shift,← pow_add]
        exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _
      exact ⟨k,hk,by omega,(Nat.dvd_add_iff_left hd').mpr hd⟩
    · have := Nat.mul_le_mul_left V (Nat.pow_le_pow_right (by decide : 0<10) h)
      exact ⟨k+V*10^t,by omega,by omega,by rwa [← add_assoc]⟩
  obtain ⟨z,hz,hz',hd'⟩ := hh
  obtain ⟨a,c,ha,hc,_,he',he''⟩ := extract (E:=0) hA hS hz
    (by simpa using hd')
  refine ⟨a,c,ha,hc,?_,by simpa using he''⟩
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<10^x)
  have := Nat.mul_le_mul_left V hS.le
  have := Nat.le_mul_of_pos_right k (by positivity : 0<10^x)
  rw [add_mul,mul_assoc]
  omega

theorem crossing (hA : A=(M*shift p+p)*10^x+S) (hS : S<10^x) (hk : 0<k)
    (he : V*A+k+V*10^t=k*10^h)
    (hb : (Nat.digits 10 p).length+x≤h+w)
    (hs : x<t) (ht : t<(Nat.digits 10 p).length+x) :
    ∃ a c j, 0<a ∧ 0<c ∧ c≤10^w*(V+k) ∧ 0<j ∧ j<(Nat.digits 10 p).length ∧
      10^w*V*p+c+10^w*V*10^j=a*shift p := by
  have hd : shift p*10^x ∣ 10^w*V*A+10^w*k+10^w*V*10^(t-x)*10^x := by
    have hh : 10^w*V*A+10^w*k+10^w*V*10^(t-x)*10^x=k*10^(h+w) := by
      rw [mul_assoc (10^w*V) (10^(t-x)),← pow_add,Nat.sub_add_cancel hs.le,pow_add]
      linear_combination 10^w*he
    rw [hh,shift,← pow_add]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ hb) k
  obtain ⟨a,c,ha,hc,hc',_,he'⟩ := extract hA hS (by positivity) hd
  exact ⟨a,c,t-x,ha,hc,by rwa [mul_add],by omega,by omega,he'⟩

theorem leading (hA : A=(M*shift p+p)*10^x+S) (hS : S<10^x) (hk : 0<k)
    (he : V*A+k+V*10^t=k*10^h)
    (hb : (Nat.digits 10 p).length+x≤h+w) (ht : t≤x) :
    ∃ a c, 0<a ∧ 0<c ∧ c≤10^w*(2*V+k) ∧ 10^w*V*p+c=a*shift p := by
  have hd : shift p*10^x ∣ 10^w*V*A+10^w*(k+V*10^t) := by
    have hh : 10^w*V*A+10^w*(k+V*10^t)=k*10^(h+w) := by
      rw [pow_add]
      linear_combination 10^w*he
    rw [hh,shift,← pow_add]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ hb) k
  obtain ⟨a,c,ha,hc,_,he',he''⟩ := extract (E:=0) hA hS
    (show 0<10^w*(k+V*10^t) by positivity) (by simpa using hd)
  refine ⟨a,c,ha,hc,?_,by simpa using he''⟩
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<10^x)
  rw [he']
  have h₀ := Nat.mul_le_mul_left (10^w*V) hS.le
  have h₁ := Nat.mul_le_mul_left (10^w*V) (Nat.pow_le_pow_right (by decide : 0 < 10) ht)
  have h₂ := Nat.le_mul_of_pos_right (10^w*k) (by positivity : 0<10^x)
  nlinarith only [h₀,h₁,h₂]

end DecimalFixedPoint.Progression
