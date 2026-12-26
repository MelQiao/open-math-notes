import TailCarry

/-! # The two small factors of the inverse congruence cannot both be near the radix -/

namespace DecimalFixedPoint.Progression

open OeisA67599

variable {m d Q R q X B K C L : ℕ}

private theorem inverse (hx : 1 < X) (hs : q < X) (hb : B ≤ X)
    (he : B*q = C*X+1) :
    C < q ∧ B < X ∧ ((X-B)*(X-q)) % X = 1 := by
  have hq : C < q := by
    apply (Nat.mul_lt_mul_right (by omega : 0 < X)).mp
    rw [mul_comm q]
    exact (show C*X < B*q by omega).trans_le (Nat.mul_le_mul_right _ hb)
  have hb' : B < X := by
    by_contra! h
    have ht := Nat.mul_le_mul_right X hq
    rw [Nat.succ_mul, mul_comm q] at ht
    rw [show B = X by omega] at he
    omega
  have hv : (X-B)*(X-q) + (B+q)*X = 1+(X+C)*X := by
    have h₁ : X-B+B = X := Nat.sub_add_cancel hb
    have h₂ : X-q+q = X := Nat.sub_add_cancel hs.le
    generalize X-B = u at h₁ ⊢
    generalize X-q = v at h₂ ⊢
    calc
      u*v + (B+q)*X = u*v + B*(v+q)+q*(u+B) := by
        rw [add_mul, ← add_assoc,h₂,h₁]
      _ = (u+B)*(v+q)+B*q := by ring
      _ = 1+(X+C)*X := by rw [h₁,h₂,he]; ring
  have ht := congrArg (fun n : ℕ => n % X) hv
  refine ⟨hq,hb',?_⟩
  simpa only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx] using ht

theorem carry_square (hx : 1 < X) (hs : q < X) (hb : B ≤ X)
    (hc : C < B) (hl : 0 < L) (he : B*q = C*X+1)
    (hkl : K+C = L*X) (hev : 2 ∣ K*C+L) : X < K^2 := by
  by_contra! hk
  have hl₁ : L = 1 := by
    have h := Nat.le_self_pow (by decide : 2 ≠ 0) K
    by_contra hn
    have h₂ := Nat.mul_le_mul_right X (by omega : 2 ≤ L)
    omega
  rw [hl₁,one_mul] at hkl
  obtain ⟨hq,hb',hv⟩ := inverse hx hs hb he
  have h₁ : X-B < K := by omega
  have h₂ : X-q < K := by omega
  have hu : (X-B)*(X-q) < X :=
    (Nat.mul_lt_mul_of_lt_of_lt h₁ h₂).trans_le (by rwa [sq] at hk)
  rw [Nat.mod_eq_of_lt hu] at hv
  have h₃ := Nat.le_mul_of_pos_right (X-B) (show 0 < X-q by omega)
  have h₄ := Nat.le_mul_of_pos_left (X-q) (show 0 < X-B by omega)
  have h₅ : X = B+1 := by omega
  have h₆ : q = B := by omega
  have h₇ : C+1 = B := by
    rw [h₆] at he
    have h₈ : C*X+1+X = B*X+1 := by rw [← he,h₅]; ring
    apply (Nat.mul_right_cancel (by omega : 0 < X))
    rw [add_mul,one_mul]
    omega
  rw [hl₁, show K = 2 by omega] at hev
  omega

theorem fifth_power_lt (hd : fits m d) (he : Q = term m d)
    (hm : 2 ≤ m) (hw : (Nat.digits 10 Q).length = d)
    (ha : a (m*Q) = m*Q) (hf : Q = R*q) (hr : 2 ≤ R) (hp : q.Prime)
    (hmax : ∀ p ∈ (m*R).primeFactors, p < q) (hb : m-10 ≤ shift q) :
    q^5 < Q^2 := by
  obtain ⟨K,C,L,z,_,_,hc,hl,hR,hB,hK,hT,_⟩ := tail_carries hd he hm hw ha hf hr hp hmax
  have hs := lt_shift q
  have hv := carry_square (hp.one_lt.trans hs) hs hb hc hl hB hK
    (hT.symm ▸ (by exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (by decide : 2 ∣ 10) _) _ : 2 ∣ 10*a m*10^z))
  rw [hf, mul_pow, show q^5 = q^3*q^2 by ring]
  apply Nat.mul_lt_mul_of_pos_right _ (pow_pos hp.pos _)
  calc
    q^3 < (shift q)^3 := Nat.pow_lt_pow_left hs (by decide)
    _ = shift q * (shift q)^2 := by ring
    _ ≤ K^2 * (shift q)^2 := Nat.mul_le_mul_right _ hv.le
    _ < R^2 := by rw [← mul_pow, hR]; exact Nat.pow_lt_pow_left (by omega) (by decide)

end DecimalFixedPoint.Progression
