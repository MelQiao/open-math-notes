import SharedLine

/-! # Three distinct prime powers cannot satisfy the reciprocal relation -/

namespace DecimalFixedPoint.Shared

variable {M N P r s v p t i j k Y : ℕ}

theorem Aligned.swap (h : Aligned M N P r s v) : Aligned M P N r v s := by
  unfold Aligned at *
  linear_combination -h

theorem Aligned.cycle (h : Aligned M N P r s v) : Aligned N P M s v r := by
  unfold Aligned at *
  linear_combination h

/-- A prime cannot have three strictly decreasing valuations on the
three cofactors when it does not divide the third penultimate prime. -/
private theorem impossible (hp : p.Prime) {e f g : ℕ} (hfe : f < e) (hgf : g < f)
    (ht : ¬p ∣ t) (hv : ¬p ∣ v)
    (h : Aligned (p^e) (p^f) (p^g*t) r s v) : False := by
  let x := p^g
  let u := p^(f-(g+1))
  let w := p^(e-(f+1))
  have hf : p^f = x*(p*u) := by
    dsimp [x,u]
    rw [← mul_assoc,← pow_succ,← pow_add,show g+1+(f-(g+1))=f by omega]
  have he : p^e = p^f*(p*w) := by
    dsimp [w]
    rw [← mul_assoc,← pow_succ,← pow_add,show f+1+(e-(f+1))=e by omega]
  rw [he,hf] at h
  change Aligned (x*(p*u)*(p*w)) (x*(p*u)) (x*t) r s v at h
  unfold Aligned at h
  have hx : 0 < x := pow_pos hp.pos _
  have hu : 0 < u := pow_pos hp.pos _
  have h₁ :
      p*(p*u^2*(p*w)^2*r+u*t*s+t^2*w*v) =
        p*(u*(p*w)^2*t*r+p*u^2*(p*w)*s)+t^2*v := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < x^3*p*u by have := hp.pos; positivity)
    linear_combination h
  have hd : p ∣ t^2*v := (Nat.dvd_add_iff_right (dvd_mul_right p _)).mpr
    (h₁ ▸ dvd_mul_right _ _)
  exact (hp.dvd_mul.mp hd).elim (fun h₂ => ht (hp.dvd_of_dvd_pow h₂)) hv

private theorem gap_not_dvd (hu : M.Coprime (10*Y)) (hk : 0 < k) (hb : k < M)
    (h : M*r=N*s+10*k*Y) : ¬M ∣ N := by
  intro hd
  have hm : M ∣ N*s+10*k*Y := h ▸ dvd_mul_right _ _
  have hi := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hd s)).mpr hm
  rw [mul_right_comm] at hi
  exact hb.not_ge (Nat.le_of_dvd hk (hu.dvd_of_dvd_mul_left hi))

private theorem all_different (h₁ : M.Coprime N) (h₂ : M.Coprime P) (h₃ : N.Coprime P)
    (hi : 0 < i) (hj : 0 < j) (hM : i < M) (hN : j < N)
    (he : N*P*j+M*N*k=M*P*i) : False := by
  have hd : M ∣ N*P*j := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_mul_right M N) k)).mpr
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_right M P) _
  have hf : N ∣ M*P*i := by
    rw [← he]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right N P) _)
      (dvd_mul_of_dvd_left (dvd_mul_left N M) _)
  have h₄ := Nat.le_of_dvd hj ((h₁.mul_right h₂).dvd_of_dvd_mul_left hd)
  have h₅ := Nat.le_of_dvd hi ((h₁.symm.mul_right h₃).dvd_of_dvd_mul_left hf)
  omega

variable {x y z e f g : ℕ}

/-- No prime power triple survives. Only the size of the three gaps,
coprimality with the place value, and the affine relation are needed. -/
theorem no_power_line (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hf : 0 < f) (hg : 0 < g) (hyv : ¬y ∣ v) (hxs : ¬x ∣ s)
    (hzr : ¬z ∣ r) (hxy : (x^e).Coprime (10*Y)) (hyy : (y^f).Coprime (10*Y))
    (h₁ : x^e*r=z^g*v+10*i*Y) (h₂ : y^f*s=z^g*v+10*j*Y)
    (hi : i=j+k) (hj : 0 < j) (hk : 0 < k)
    (hM : i < x^e) (hN : j < y^f)
    (he : y^f*z^g*j+x^e*y^f*k=x^e*z^g*i) : False := by
  have h := aligned h₁ h₂ hi he
  have h₃ : x^e*r=y^f*s+10*k*Y := by rw [h₁,h₂,hi];ring
  have hxy' := gap_not_dvd hxy hk (by omega : k < x^e) h₃
  have hxz' := gap_not_dvd hxy (by omega : 0 < i) hM h₁
  have hyz' := gap_not_dvd hyy hj hN h₂
  by_cases hxy'' : x=y
  · subst y
    have hfe : f < e := by by_contra! hn;exact hxy' (pow_dvd_pow x hn)
    by_cases hxz : x=z
    · subst z
      have hgf : g < f := by by_contra! hn;exact hyz' (pow_dvd_pow x hn)
      apply impossible (t:=1) (r:=r) (s:=s) hx hfe hgf (hx.not_dvd_one) hyv
      simpa only [mul_one] using h
    have hnd : ¬x ∣ z^g := hx.coprime_iff_not_dvd.mp
      (((Nat.coprime_primes hx hz).mpr hxz).pow_right _)
    apply impossible (r:=r) (s:=s) hx hfe hf hnd hyv
    simpa only [pow_zero,one_mul] using h
  by_cases hxz : x=z
  · subst z
    have hge : g < e := by by_contra! hn;exact hxz' (pow_dvd_pow x hn)
    have hnd : ¬x ∣ y^f := hx.coprime_iff_not_dvd.mp
      (((Nat.coprime_primes hx hy).mpr hxy'').pow_right _)
    apply impossible (r:=r) (s:=v) hx hge hg hnd hxs
    simpa only [pow_zero,one_mul] using h.swap
  by_cases hyz : y=z
  · subst z
    have hgf : g < f := by by_contra! hn;exact hyz' (pow_dvd_pow y hn)
    have hnd : ¬y ∣ x^e := hy.coprime_iff_not_dvd.mp
      (((Nat.coprime_primes hx hy).mpr hxy'').symm.pow_right _)
    apply impossible (r:=s) (s:=v) hy hgf hg hnd hzr
    simpa only [pow_zero,one_mul] using h.cycle
  exact all_different ((((Nat.coprime_primes hx hy).mpr hxy'').pow_left _).pow_right _)
    ((((Nat.coprime_primes hx hz).mpr hxz).pow_left _).pow_right _)
    ((((Nat.coprime_primes hy hz).mpr hyz).pow_left _).pow_right _)
    (by omega) hj hM hN he

end DecimalFixedPoint.Shared
