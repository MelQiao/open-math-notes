import OrderGrid

/-! # A quadratic lower bound for every period of a divisor -/

namespace DecimalFixedPoint.PowerOrder

variable {A D f h u v t i j k l : ℕ}

private theorem size (h₁ : Hex u v t i j) (h₂ : Hex u v t k l) (hjl : j ≤ l)
    (hu : 0 < u) (hv : 0 < v) (ha : A^u ≤ 10^v) :
    10^(i-min i k) + 10^(k-min i k)*A^(l-j) < 2*10^(2*(v*t)) := by
  have hl : 10^(i-min i k) < 10^(2*(v*t)) :=
    Nat.pow_lt_pow_right (by decide) ((Nat.sub_le i _).trans_lt h₁.left)
  rw [two_mul]
  apply Nat.add_lt_add hl
  have hjl' : l-j < 2*(u*t) := (Nat.sub_le _ _).trans_lt h₂.right
  have ht : (k-min i k)*u+v*(l-j)<2*(v*t)*u := by
    rcases le_total i k with h|h
    · rw [min_eq_left h,Nat.sub_mul,Nat.mul_sub]
      have hi := Nat.mul_le_mul_right u h
      have hj := Nat.mul_le_mul_left v hjl
      linarith only [h₁.low,h₂.high,Nat.sub_add_cancel hi,Nat.sub_add_cancel hj]
    rw [min_eq_right h,Nat.sub_self,zero_mul,zero_add]
    linarith only [Nat.mul_lt_mul_of_pos_left hjl' hv]
  apply (Nat.pow_lt_pow_iff_left hu.ne').mp
  rw [mul_pow,← pow_mul A,mul_comm (l-j),pow_mul A]
  have ha' := Nat.pow_le_pow_left ha (l-j)
  apply (Nat.mul_le_mul_left _ ha').trans_lt
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by decide) ht

def label (D u t i j : ℕ) := i+D*(2*(u*t)-j)

private theorem apart (hd : f ∣ A*10^D+1) (ha : ∀ r : ℕ, A ≠ 10^r)
    (hu : 0 < u) (hv : 0 < v) (hw : A^u ≤ 10^v) (hf : 2*10^(2*(v*t)) ≤ f)
    (hh : 10^h ≡ 1 [MOD f])
    (h₁ : Hex u v t i j) (h₂ : Hex u v t k l) (hjl : j ≤ l)
    (hc : label D u t i j ≡ label D u t k l [MOD h]) :
    i = k ∧ j = l := by
  have hc' : i+D*(l-j) ≡ k [MOD h] := by
    have eq : 2*(u*t)-j=(l-j)+(2*(u*t)-l) := by have := h₂.right; omega
    unfold label at hc
    rw [eq,mul_add,← add_assoc] at hc
    exact Nat.ModEq.add_right_cancel' _ hc
  have hcm : (i-min i k)+D*(l-j) ≡ k-min i k [MOD h] := by
    apply Nat.ModEq.add_left_cancel' (min i k)
    rw [← add_assoc,Nat.add_sub_of_le (min_le_left ..),Nat.add_sub_of_le (min_le_right ..)]
    exact hc'
  obtain ⟨hj,hi⟩ := small ha hd ((size h₁ h₂ hjl hu hv hw).trans_le hf) (raise hh hcm)
  omega

theorem packing (hu : 0 < u) (hv : 0 < v) (hp : 0 < h)
    (L : ℕ → ℕ → ℕ) (inj : ∀ {i j k l}, Hex u v t i j → Hex u v t k l → j ≤ l →
      L i j ≡ L k l [MOD h] → i = k ∧ j = l) :
    3*u*v*t^2 ≤ h := by
  let g (p : Input u v t) : Fin h :=
    ⟨L (point p).1 (point p).2 % h,Nat.mod_lt _ hp⟩
  have hinj : Function.Injective g := by
    intro p q he
    have hc : L (point p).1 (point p).2 ≡
        L (point q).1 (point q).2 [MOD h] := congrArg Fin.val he
    apply point_inj
    have h₁ := in_hex hu hv p
    have h₂ := in_hex hu hv q
    rcases le_total (point p).2 (point q).2 with hl|hl
    · exact Prod.ext_iff.mpr (inj h₁ h₂ hl hc)
    exact (Prod.ext_iff.mpr (inj h₂ h₁ hl hc.symm)).symm
  have hc := Fintype.card_le_of_injective g hinj
  simp only [Input,Fintype.card_prod,Fintype.card_fin] at hc
  linarith only [hc]

theorem quadratic (hd : f ∣ A*10^D+1) (ha : ∀ r : ℕ, A ≠ 10^r)
    (hu : 0 < u) (hv : 0 < v) (hw : A^u ≤ 10^v) (hf : 2*10^(2*(v*t)) ≤ f)
    (hp : 0 < h) (hh : 10^h ≡ 1 [MOD f]) :
    3*u*v*t^2 ≤ h :=
  packing hu hv hp (label D u t) (apart hd ha hu hv hw hf hh)

end DecimalFixedPoint.PowerOrder
