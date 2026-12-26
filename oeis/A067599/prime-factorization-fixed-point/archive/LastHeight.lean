import LastValue

/-! # Bounding an affine description of the last prime, with no bound on its width -/

namespace DecimalFixedPoint.Affine

variable {M A L U i q r P R a c : ℕ} {b : ℤ}

private theorem lower (hm : 2000 ≤ M) (hq : 0 < q) :
    100*shift q ≤ M*q ∧ M*shift q ≤ 20*(M*q-100*shift q) := by
  have h₁ := Nat.mul_le_mul_left M (shift_le hq)
  have h₂ := Nat.mul_le_mul_right (shift q) hm
  rw [mul_left_comm] at h₁
  omega

private theorem leading (hL : L < q) (hq : 0 < q) (h : (c:ℤ)*q=(a:ℤ)*shift q+b)
    (hb : b.natAbs ≤ L) : c ≤ 10*a := by
  by_contra! hh
  have ht := Nat.mul_le_mul_right q hh
  have hv := Nat.mul_le_mul_left a (shift_le hq)
  rw [Nat.succ_mul] at ht
  zify at ht hv hL
  linarith [show b ≤ (L:ℤ) by omega]

private theorem last_dvd (hg : Good M)
    (hs : shift q=10^i*R) (he : P+100*shift q=M*q)
    (hd : P ∣ M+10*shift q*(10*M*A*R+(M+100)))
    (h : (c:ℤ)*q=(a:ℤ)*shift q+b) (hu : U+100*c=M*a) :
    P ∣ (lastValue M A U i b).natAbs := by
  have hc : ((10^i*U:ℕ):ℤ)*R ≡ -(M:ℤ)*b [ZMOD P] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(c:ℤ),?_⟩
    zify at he hu hs
    push_cast
    linear_combination (M:ℤ)*h + (c:ℤ)*he - (shift q:ℤ)*hu + (U:ℤ)*hs
  have ht := divides (d:=1) (i:=i) (j:=0) hd (by simpa using hs) hc
  rw [last_eval] at ht
  have hx := Int.natAbs_dvd_natAbs.mpr ht
  simp only [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow,
    show (10:ℤ).natAbs=10 from rfl] at hx
  exact (last_coprime (i:=i) hg he hd).dvd_of_dvd_mul_left hx

theorem last_remainder_at (hm : 2200 < M) (hA : 100*A+100 < M)
    (hg : Good M) (hr : 0 < r) (hq : r < q)
    (hd : M*q-100*shift q ∣ M+10*shift q*(10*M*A*shift r+(M+100)))
    (hs : shift q=10^i*shift r)
    (h : (c:ℤ)*q=(a:ℤ)*shift q+b) (ha : 0<a) (ha' : a ≤ L) (hb : b.natAbs ≤ L)
    (hbig : 20*(M*L)^2 < shift r) :
    ∃ U : ℕ, 0 < U ∧ U+100*c=M*a ∧ lastValue M A U i b=0 := by
  have hm' : 0 < M := by omega
  have hq' : 0 < q := by omega
  have hl : L < q := by
    have h₀ := Nat.le_mul_of_pos_left L hm'
    have h₁ := Nat.le_self_pow (by decide : 2 ≠ 0) (M*L)
    have h₂ := shift_le hr
    omega
  have hc := leading hl hq' h hb
  let U := M*a-100*c
  have hu : U+100*c=M*a := by
    dsimp [U]
    have h₀ := Nat.mul_lt_mul_of_pos_right hm ha
    omega
  have hu' : 0<U := by
    have h₀ := Nat.mul_lt_mul_of_pos_right hm ha
    omega
  obtain ⟨hx,hy⟩ := lower (M:=M) (by omega) hq'
  refine ⟨U,hu',hu,?_⟩
  by_contra hn
  have ht := Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (last_dvd hg hs (Nat.sub_add_cancel hx) hd h hu)
  have hk := ht.trans (last_abs hA ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ ha')) hb)
  have he : M*10^i*shift r ≤ M*10^i*(20*(M*L)^2) := by
    rw [mul_assoc,← hs]
    exact hy.trans ((Nat.mul_le_mul_left _ hk).trans_eq (by ring))
  exact not_lt_of_ge (Nat.le_of_mul_le_mul_left he (by positivity)) hbig

theorem last_remainder (hm : 2200 < M) (hA : 100*A+100 < M)
    (hg : Good M) (hr : 0 < r) (hq : r < q)
    (hd : M*q-100*shift q ∣ M+10*shift q*(10*M*A*shift r+(M+100)))
    (hs : shift q=10^i*shift r)
    (h : (c:ℤ)*q=(a:ℤ)*shift q+b) (ha : 0<a) (ha' : a ≤ L) (hb : b.natAbs ≤ L)
    (hbig : 20*(M*L)^2 < shift r) :
    ∃ U : ℕ, 0 < U ∧ lastValue M A U i b=0 := by
  obtain ⟨U,hu,_,he⟩ := last_remainder_at hm hA hg hr hq hd hs h ha ha' hb hbig
  exact ⟨U,hu,he⟩

theorem last_height (hm : 2200 < M) (hA : 100*A+100 < M)
    (hg : Good M) (hr : 0 < r) (hq : r < q)
    (hd : M*q-100*shift q ∣ M+10*shift q*(10*M*A*shift r+(M+100)))
    (hs : shift q=10^i*shift r)
    (h : (c:ℤ)*q=(a:ℤ)*shift q+b) (ha : 0<a) (ha' : a ≤ L) (hb : b.natAbs ≤ L)
    (hbig : 20*(M*L)^2 < shift r) :
    ∃ u : ℕ, 0 < u ∧ evalAt M A 1 i 0 u (-(M:ℤ)*b)=0 := by
  obtain ⟨U,hu,hz⟩ := last_remainder hm hA hg hr hq hd hs h ha ha' hb hbig
  refine ⟨10^i*U,by positivity,?_⟩
  rw [last_eval,hz,mul_zero]

end DecimalFixedPoint.Affine
