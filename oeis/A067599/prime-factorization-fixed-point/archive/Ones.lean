import Triple

/-! # The cofactor of a repunit final prime and the penultimate block -/

namespace DecimalFixedPoint.Ones

open OeisA67599

variable {m M A K r q R T : ℕ}

private def witness (d : ℕ) :=
  if d=5 then 41 else if d=7 then 239 else if d=11 then 21649 else
  if d=13 then 53 else if d=17 then 2071723 else if d%2=0 then 11 else 3

theorem long (hq : q.Prime) (hl : 11 < q) (hd : 9*q+1=shift q) :
    10^19 ≤ shift q := by
  have hc : ∀ i : Fin 19, 3 ≤ i.val →
      let n := (10^i.val-1)/9
      1 < witness i.val ∧ witness i.val < n ∧ witness i.val ∣ n := by decide +kernel
  have hk : 3 ≤ (Nat.digits 10 q).length := by
    by_contra! h
    have ht := Nat.pow_le_pow_right (by decide : 0 < 10) (show (Nat.digits 10 q).length ≤ 2 by omega)
    unfold shift at hd
    omega
  unfold shift
  apply Nat.pow_le_pow_right (by decide)
  by_contra! h
  have ht : (shift q-1)/9=q := by omega
  have hw := hc ⟨_,h⟩ hk
  change 1 < _ ∧ _ < (shift q-1)/9 ∧ _ ∣ (shift q-1)/9 at hw
  rw [ht] at hw
  rcases hq.eq_one_or_self_of_dvd _ hw.2.2 with h'|h' <;> omega

theorem cofactor (hm : 2 ≤ m) (hq : q.Prime) (hmax : ∀ p ∈ m.primeFactors, p < q)
    (ha : a (m*q)=m*q) (hd : 9*q+1=shift q) :
    ∃ k, 0 < k ∧ m=k*shift q+1 ∧ k*q=10*a m+1 := by
  rw [append_prime hm hq hmax] at ha
  have ht : (m-1)*q=shift q*(10*a m+1) := by
    rw [Nat.sub_mul,one_mul]
    apply Nat.sub_eq_of_eq_add
    linear_combination -ha + hd
  have hc : (shift q).Coprime q := by
    rw [← hd,mul_comm,add_comm]
    exact (Nat.coprime_add_mul_left_left _ _ _).mpr (Nat.coprime_one_left _)
  obtain ⟨k,hk⟩ := hc.dvd_of_dvd_mul_right (show shift q ∣ (m-1)*q by
    rw [ht]; exact dvd_mul_right _ _)
  rw [hk,mul_assoc] at ht
  have he := Nat.eq_of_mul_eq_mul_left (shift_pos q) ht
  have hp : 0 < k := by
    by_contra! h
    rw [show k=0 by omega,zero_mul] at he
    omega
  exact ⟨k,hp,by rw [mul_comm]; omega,he⟩

private theorem equation (h₁ : M*r=K*(T*R)+1) (h₂ : K*q=100*A*R+100*r+11)
    (hq : 9*q+1=T*R) :
    (M*K*T)*R=(900*K*T+900*A*M)*R+(M*(K+99)+900) := by
  linear_combination 900*h₁ + 9*M*h₂ - M*K*hq

private theorem places {D : ℕ} (hd : D ∣ T) (hd' : D ∣ 900)
    (he : (M*K*T)*R=(900*K*T+900*A*M)*R+(M*(K+99)+900)) :
    D*R ≤ M*(K+99)+900 := by
  have h₁ := Nat.mul_dvd_mul (dvd_mul_of_dvd_right hd (M*K)) (dvd_refl R)
  have h₂ : D ∣ 900*K*T+900*A*M :=
    dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd' _) _)
  rw [he] at h₁
  exact Nat.le_of_dvd (by omega) ((Nat.dvd_add_iff_right
    (Nat.mul_dvd_mul h₂ (dvd_refl R))).mpr h₁)

theorem leading_bound {i : ℕ} (hk : 0 < K) (h₁ : M*r=K*(10^i*R)+1)
    (h₂ : K*q=100*A*R+100*r+11) (hq : 9*q+1=10^i*R) :
    10^i*R ≤ (M+9)*(K*10^i+100) := by
  have he := equation h₁ h₂ hq
  rcases le_or_gt 2 i with hi|hi
  · have h := places (pow_dvd_pow 10 hi) (by decide) he
    have ht : 10^i ≤ K*10^i := Nat.le_mul_of_pos_left _ hk
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 100)
    nlinarith only [Nat.mul_le_mul_left (10^i) h,ht,Nat.mul_le_mul_left M ht,
      Nat.zero_le M]
  · have h := places (dvd_refl (10^i))
      (dvd_trans (pow_dvd_pow 10 (show i ≤ 2 by omega)) (by decide : 10^2 ∣ 900)) he
    have ht : K ≤ K*10^i := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith [Nat.mul_le_mul_left M ht]

end DecimalFixedPoint.Ones
