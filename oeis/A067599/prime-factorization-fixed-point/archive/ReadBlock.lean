import PositiveFold
import PeriodCode

/-! # Read a nonterminal prime from an ordinary integer quotient -/

namespace DecimalFixedPoint.ReadBack

open OeisA67599 Progression

variable {n B P X S F Y G p m A D Q k x J l w : ℕ}

/-- A strictly positive tail difference keeps both coefficients positive. -/
theorem block (hn : n=(Y*P+p)*X+S) (hs : S<X) (hp : p<P)
    (h : G<F*S) (hd : P*X ∣ F*n-G) :
    ∃ U V, 0<U ∧ U≤F ∧ 0<V ∧ V≤F ∧ F*p+V=U*P := by
  have hx : 0<X := by omega
  have h₀ : F*n-G = (F*Y)*(P*X)+(F*p*X+(F*S-G)) := by
    rw [hn,mul_add,Nat.add_sub_assoc h.le]
    rw [← add_assoc]
    congr 1
    ring
  rw [h₀] at hd
  have h₁ := (Nat.dvd_add_iff_right (dvd_mul_left (P*X) (F*Y))).mpr hd
  obtain ⟨V,hV⟩ := (Nat.dvd_add_iff_right (dvd_mul_left X (F*p))).mpr
    (dvd_trans (dvd_mul_left X P) h₁)
  rw [hV,mul_comm X V,← add_mul] at h₁
  obtain ⟨U,hU⟩ := (Nat.mul_dvd_mul_iff_right hx).mp h₁
  have hv : 0<V := by
    by_contra! h'
    rw [show V=0 by omega,mul_zero] at hV
    omega
  have hu : 0<U := by
    by_contra! h'
    rw [show U=0 by omega,mul_zero] at hU
    omega
  have hv' : V≤F := by
    apply Nat.le_of_mul_le_mul_left _ hx
    rw [mul_comm X F]
    have := Nat.mul_le_mul_left F hs.le
    omega
  have hu' : U≤F := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<P by omega)
    have ht := Nat.mul_le_mul_left F (show p+1≤P by omega)
    rw [Nat.mul_succ,mul_comm F P] at ht
    omega
  exact ⟨U,V,hu,hu',hv,hv',hU.trans (mul_comm _ _)⟩

theorem interior (hm : m=B+10) (hb : 10<B) (hS : 2≤S) (hS' : S<10^x)
    (hn : m*Q=(Y*10^k+p)*10^x+S) (hp : p<10^k)
    (he : B*Q=A*10^D+1) (hj : k+x≤D+J)
    (hw : B*10^J≤10^w) :
    ∃ U V, 0<U ∧ U≤10^w ∧ 0<V ∧ V≤10^w ∧ U*10^k ≡ V [MOD p] := by
  have hs : m*10^J < B*10^J*S := by
    have hh := Nat.mul_le_mul_left B hS
    rw [mul_right_comm B]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have hd : 10^k*10^x ∣ B*10^J*(m*Q)-m*10^J := by
    have h' : B*10^J*(m*Q)=m*A*10^(D+J)+m*10^J := by
      calc
        _ = m*(B*Q)*10^J := by ring
        _ = _ := by rw [he,pow_add];ring
    rw [h',Nat.add_sub_cancel,←pow_add]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 10 hj) _
  obtain ⟨U,V,hu,hu',hv,hv',hh⟩ := block hn hS' hp hs hd
  refine ⟨U,V,hu,hu'.trans hw,hv,hv'.trans hw,?_⟩
  rw [←hh,Nat.ModEq,mul_comm _ p,Nat.mul_add_mod]


theorem digit_one (hm : m=B+10) (he : B*Q=A*10^D+1) (hd : 0<D) :
    m*Q ≡ 1 [MOD 10] := by
  rw [hm,add_mul,he]
  have h : 10 ∣ A*10^D := dvd_mul_of_dvd_right
    (dvd_pow_self 10 hd.ne') _
  obtain ⟨t,ht⟩ := h
  rw [ht,Nat.ModEq,Nat.add_mul_mod_self_left,Nat.mul_add_mod]

theorem tail_size (hm : m=B+10) (he : B*Q=A*10^D+1) (hd : 2≤D)
    (hn : m*Q=Y*10^x+S) (hx : 2≤x) : 2≤S := by
  have hs : S ≡ 1 [MOD 10] := by
    have h := digit_one hm he (by omega)
    rw [hn] at h
    obtain ⟨a,ha⟩ : 10 ∣ Y*10^x := dvd_mul_of_dvd_right
      (dvd_pow_self 10 (by omega : x≠0)) _
    rw [ha,Nat.ModEq,Nat.mul_add_mod] at h
    exact h
  by_contra! hu
  have ho : S=1 := by
    rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : S<10),Nat.mod_eq_of_lt (by decide)] at hs
    exact hs
  have h₁ : 100 ∣ 10*Q+1-1 := by
    obtain ⟨t,ht⟩ : 100 ∣ Y*10^x := dvd_mul_of_dvd_right
      (Nat.pow_dvd_pow 10 hx : 10^2 ∣ _) _
    obtain ⟨v,hv⟩ : 100 ∣ A*10^D := dvd_mul_of_dvd_right
      (Nat.pow_dvd_pow 10 hd : 10^2 ∣ _) _
    rw [hm,add_mul,he,ht,hv,ho] at hn
    omega
  have h₂ : 10 ∣ Q := by
    rw [Nat.add_sub_cancel] at h₁
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0<10)).mp h₁
  have h₃ : 10 ∣ B*Q := dvd_mul_of_dvd_right h₂ _
  rw [he] at h₃
  have h₄ : 10 ∣ A*10^D := dvd_mul_of_dvd_right
    (dvd_pow_self 10 (by omega : D≠0)) _
  omega

end DecimalFixedPoint.ReadBack

