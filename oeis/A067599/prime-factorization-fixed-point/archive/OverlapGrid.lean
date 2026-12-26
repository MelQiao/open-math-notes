import OrderBound

/-! # A common multiple of every short-period divisor, uniform in the starting digit -/

namespace DecimalFixedPoint.Overlap

open Finset PowerOrder

variable {A D f h t i j k l : ℕ}

private def gap (a b : ℕ) := if a = b then 1 else a - b + (b - a)

private theorem gap_pos (a b : ℕ) : 0 < gap a b := by
  unfold gap
  split <;> omega

private theorem gap_le {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) (hc : 0 < c) :
    gap a b ≤ c := by
  unfold gap
  split <;> omega

private theorem gap_dvd {a b : ℕ} (he : a ≡ b [MOD f]) (hne : a ≠ b) : f ∣ gap a b := by
  rw [gap, if_neg hne]
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add]
    exact (Nat.modEq_iff_dvd' h).mp he
  rw [Nat.sub_eq_zero_of_le h,add_zero]
  exact (Nat.modEq_iff_dvd' h).mp he.symm

private def entry (A i j : ℕ) :=
  gap ((10^i)^2) ((A^j)^2) * gap 1 ((10^i*A^j)^2)

def mesh (A t : ℕ) := ∏ i ∈ range (2*t), ∏ j ∈ range (2*t), entry A i j

theorem mesh_pos (A t : ℕ) : 0 < mesh A t :=
  prod_pos fun _ _ => prod_pos fun _ _ => Nat.mul_pos (gap_pos ..) (gap_pos ..)

private theorem entry_le (hp : 0 < A) (hi : i < 2*t) (hj : j < 2*t) :
    entry A i j ≤ (10*A)^(8*t) := by
  let L := (10*A)^(2*t)
  have hl : 0 < L := by unfold L; positivity
  have ht : 10^i * A^j ≤ L := by
    unfold L
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi.le)
      (Nat.pow_le_pow_right hp hj.le)
  have hx := (Nat.le_mul_of_pos_right _ (pow_pos hp j)).trans ht
  have hy := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 10^i)).trans ht
  have he : (10*A)^(8*t) = L^2 * L^2 := by
    unfold L
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  rw [he]
  exact Nat.mul_le_mul (gap_le (Nat.pow_le_pow_left hx 2) (Nat.pow_le_pow_left hy 2)
    (by positivity)) (gap_le (Nat.succ_le_of_lt (by positivity)) (Nat.pow_le_pow_left ht 2) (by positivity))

theorem mesh_le (hp : 0 < A) (t : ℕ) : mesh A t ≤ (10*A)^(32*t^3) := by
  calc
    mesh A t ≤ ∏ _i ∈ range (2*t), ∏ _j ∈ range (2*t), (10*A)^(8*t) := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro i hi
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      exact fun _ hj => entry_le hp (mem_range.mp hi) (mem_range.mp hj)
    _ = _ := by
      simp only [prod_const,card_range,← pow_mul]
      ring

private theorem square_mod {u : ℕ} (hd : f ∣ u + 1) : u^2 ≡ 1 [MOD f] := by
  have hh := Nat.modEq_zero_iff_dvd.mpr hd
  have hu := hh.mul_left u
  rw [mul_add,mul_one,mul_zero,← pow_two] at hu
  exact Nat.ModEq.add_right_cancel' u (hu.trans (by rw [add_comm];exact hh.symm))

private theorem reduce {x y : ℕ} (hd : f ∣ A*10^D+1)
    (he : 10^(x+D*j) ≡ 10^y [MOD f]) : (10^x)^2 ≡ (10^y*A^j)^2 [MOD f] := by
  have hh := (he.mul_right (A^j)).pow 2
  rw [pow_add,mul_assoc,pow_mul,← mul_pow,mul_comm (10^D),mul_pow,← pow_mul (A*10^D),
    mul_comm j,pow_mul (A*10^D)] at hh
  have hc := ((square_mod hd).pow j).mul_left ((10^x)^2)
  rw [one_pow,mul_one] at hc
  exact hc.symm.trans hh

private theorem sep {x y : ℕ} (ha : ∀ r : ℕ, A ≠ 10^r)
    (he : 10^x = 10^y*A^j) : j = 0 ∧ x = y := by
  by_cases hj : j = 0
  · rw [hj,pow_zero,mul_one] at he
    exact ⟨hj,Nat.pow_right_injective (by decide : 2 ≤ 10) he⟩
  have hy : y ≤ x := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp
    have ht : 0 < A^j := Nat.pos_of_dvd_of_pos (he ▸ dvd_mul_left _ _) (by positivity : 0 < 10^x)
    exact (Nat.le_mul_of_pos_right _ ht).trans he.ge
  exfalso
  apply independent ha hj (x-y)
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 10^y)
  rw [← he,← pow_add,Nat.add_sub_of_le hy]

private theorem clash (hd : f ∣ A*10^D+1) (ha : ∀ r : ℕ, A ≠ 10^r)
    (hh : 10^h ≡ 1 [MOD f]) (hn : ¬ f ∣ mesh A t)
    (h₁ : Hex 1 1 t i j) (h₂ : Hex 1 1 t k l) (hjl : j ≤ l)
    (hc : label D 1 t i j ≡ label D 1 t k l [MOD h]) :
    i = k ∧ j = l := by
  have hi := h₁.left
  have hk := h₂.left
  have hl := h₂.right
  have hc' : i+D*(l-j) ≡ k [MOD h] := by
    have eq : 2*(1*t)-j=(l-j)+(2*(1*t)-l) := by omega
    unfold label at hc
    rw [eq,mul_add,← add_assoc] at hc
    exact Nat.ModEq.add_right_cancel' _ hc
  have hcm : (i-min i k)+D*(l-j) ≡ k-min i k [MOD h] := by
    apply Nat.ModEq.add_left_cancel' (min i k)
    rw [← add_assoc,Nat.add_sub_of_le (min_le_left ..),Nat.add_sub_of_le (min_le_right ..)]
    exact hc'
  have he := reduce hd (raise hh hcm)
  have no (a : ℕ) (hh' : a < 2*t) : ¬ f ∣ entry A a (l-j) := by
    intro hf
    apply hn
    apply dvd_trans (dvd_trans hf (dvd_prod_of_mem (entry A a)
      (mem_range.mpr (by omega : l-j < 2*t))))
    exact dvd_prod_of_mem _ (mem_range.mpr hh')
  have hx : 10^(i-min i k) = 10^(k-min i k)*A^(l-j) := by
    apply Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0)
    by_contra hne
    have hdv := gap_dvd he hne
    rcases le_total i k with h|h
    · rw [min_eq_left h,Nat.sub_self,pow_zero,one_pow] at hdv
      exact no (k-i) (by omega) (dvd_mul_of_dvd_right hdv _)
    rw [min_eq_right h,Nat.sub_self,pow_zero,one_mul] at hdv
    exact no (i-k) (by omega) (dvd_mul_of_dvd_left hdv _)
  obtain ⟨h₃,h₄⟩ := sep ha hx
  omega

/-- One mesh works for all values of D and all periods below 3t². -/
theorem mesh_dvd (hd : f ∣ A*10^D+1) (ha : ∀ r : ℕ, A ≠ 10^r)
    (hh : 10^h ≡ 1 [MOD f]) (hp : 0 < h) (ht : h < 3*t^2) : f ∣ mesh A t := by
  by_contra hn
  have hb := packing (u:=1) (v:=1) (t:=t) (by decide) (by decide) hp
    (label D 1 t) (clash hd ha hh hn)
  omega

end DecimalFixedPoint.Overlap
