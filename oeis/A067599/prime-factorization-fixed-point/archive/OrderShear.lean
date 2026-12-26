import OrderBound

/-!
# A tighter packing for A = 74

Shifting row j by floor(3*j/10) makes use of the common power
of two in the two sides when ten and 74 appear on opposite sides.
-/

namespace DecimalFixedPoint.PowerOrder

variable {t x y r w i j k l D f h : ℕ}

private theorem scaled (he : 100*y+187*r < 100*(18*t+1)+30*w) :
    10^y*74^r < 10^(18*t+1)*2^w := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 100 ≠ 0)).mp
  rw [mul_pow,mul_pow,← pow_mul 74,mul_comm r,pow_mul 74,← pow_mul 2,mul_comm w,pow_mul 2]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by decide +kernel : 74^100 ≤ 10^187) r)).trans_lt
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by decide +kernel : 10^30 ≤ 2^100) w))
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by linarith only [he])

private theorem bounds (h₁ : Hex 5 9 t i j) (h₂ : Hex 5 9 t k l) (hjl : j ≤ l)
    (hs : i+(3*l/10-3*j/10)+y=k+x) (hz : x = 0 ∨ y = 0)
    (hr : r=l-j) (hw : w=min x r) :
    10^x+10^y*74^r < 2*10^(18*t+1)*2^w := by
  have hi := h₁.left
  have hj := h₂.right
  have hk := h₁.low
  have hl := h₂.high
  rw [mul_assoc,two_mul]
  apply Nat.add_lt_add
  · simpa only [pow_zero,mul_one] using
      (scaled (y:=x) (r:=0) (t:=t) (w:=w) (by omega))
  · exact scaled (by omega)

private def tilted (D t i j : ℕ) := label D 5 t (i+(3*t-3*j/10)) j

theorem even74 (hd : f ∣ 74*10^D+1) (ha : ∀ a : ℕ, 74 ≠ 10^a)
    (hf : 2*10^(18*t+1) ≤ f) (hp : 0 < h) (hh : 10^h ≡ 1 [MOD f]) :
    135*t^2 ≤ h := by
  apply packing (u:=5) (v:=9) (t:=t) (by decide) (by decide) hp (tilted D t)
  intro i j k l h₁ h₂ hjl hc
  let s := 3*l/10-3*j/10
  let x := i+s-min (i+s) k
  let y := k-min (i+s) k
  let w := min x (l-j)
  have hc' : i+s+D*(l-j) ≡ k [MOD h] := by
    have hl := h₂.right
    have eq : 2*(5*t)-j=(l-j)+(2*(5*t)-l) := by omega
    have eq' : 3*t-3*j/10=s+(3*t-3*l/10) := by unfold s;omega
    unfold tilted label at hc
    rw [eq,mul_add,← add_assoc] at hc
    have ha' := Nat.ModEq.add_right_cancel' _ hc
    rw [eq',← add_assoc,add_right_comm] at ha'
    exact Nat.ModEq.add_right_cancel' _ ha'
  have hcm : x+D*(l-j) ≡ y [MOD h] := by
    apply Nat.ModEq.add_left_cancel' (min (i+s) k)
    unfold x y
    rw [← add_assoc,Nat.add_sub_of_le (min_le_left ..),Nat.add_sub_of_le (min_le_right ..)]
    exact hc'
  have hs : i+s+y=k+x := by unfold x y;omega
  have hz : x=0 ∨ y=0 := by unfold x y;omega
  have hl := bounds h₁ h₂ hjl hs hz rfl (show w=min x (l-j) from rfl)
  have ht : Nat.Coprime 2 f := by
    apply Nat.Coprime.coprime_dvd_right hd
    rw [show 74*10^D+1=1+37*10^D*2 by ring]
    exact (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_one_right _)
  have hx : 2^w ∣ 10^x :=
    (Nat.pow_dvd_pow 2 (min_le_left _ _)).trans (pow_dvd_pow_of_dvd (by decide) _)
  have hy : 2^w ∣ 74^(l-j) :=
    (Nat.pow_dvd_pow 2 (min_le_right _ _)).trans (pow_dvd_pow_of_dvd (by decide) _)
  obtain ⟨hj,hi⟩ := small_common ha hd (ht.pow_left w).symm hx (dvd_mul_of_dvd_right hy _)
    (hl.trans_le (Nat.mul_le_mul_right _ hf)) (raise hh hcm)
  have h' : j=l := by omega
  have : s=0 := by unfold s;rw [h',Nat.sub_self]
  omega

end DecimalFixedPoint.PowerOrder
