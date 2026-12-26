import Erdos686.Center

/-!
# From the center interval to an abc triple

The radical is the product of the distinct prime factors. All conclusions
up to and including the power inequality use only the product equation,
the separation of the blocks and elementary arithmetic.
-/

open Finset

namespace Erdos686

private lemma bernoulli_gap {k : ℕ} {x y v : ℝ} (hk : 0 < k)
    (hv : 0 < v) (hy : 0 < y) (hyx : y < x) (hvx : v ≤ x)
    (he : v * (x - y) < k) :
    v^2 * (x^k - y^k) < (k : ℝ)^2 * x^k := by
  have hx := hy.trans hyx
  have ht : 0 < y / x := div_pos hy hx
  have hb := one_add_mul_le_pow (show -2 ≤ y/x - 1 by linarith) k
  rw [show 1 + (y/x - 1) = y/x by ring, div_pow] at hb
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hu : v^2 * (1 - y/x) < k := by
    field_simp
    nlinarith [mul_lt_mul_of_pos_left he hv, mul_le_mul_of_nonneg_left hvx hk'.le]
  have hq : v^2 * (1 - y^k / x^k) < (k : ℝ)^2 := by
    have h₁ : 1 - y^k / x^k ≤ k * (1 - y/x) := by linarith
    refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg v)).trans_lt ?_
    nlinarith [mul_lt_mul_of_pos_left hu hk']
  field_simp at hq
  exact hq.trans_eq (mul_comm _ _)

private lemma center_power {k n m : ℕ} (hk : 2 ≤ k) (hm : m ≥ n + k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m + i)) / (∏ i ∈ Icc 1 k, (n + i))) :
    let u := 2*m + k + 1
    let v := 2*n + k + 1
    u < 2*v ∧ u^k < 4*v^k ∧ v^2 * (4*v^k - u^k) < k^2 * (4*v^k) := by
  let a := (4 : ℝ) ^ (k : ℝ)⁻¹
  let v := 2 * (n : ℝ) + k + 1
  let u := 2 * (m : ℝ) + k + 1
  have hv : 0 < v := by unfold v; positivity
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨h₁, h₂, h₃, _⟩ := four_interval hk hm h
  obtain ⟨_, h₄, _⟩ := four_error hk hm h
  have h₅ : a ^ k = 4 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have hav : u < a * v := (div_lt_iff₀ hv).mp h₂
  have hvu : v < u := by simpa only [one_mul] using (lt_div_iff₀ hv).mp h₁
  have ha : a ≤ 2 := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    exact h₃.trans (by linarith [(div_le_one (by linarith : (0 : ℝ) < k)).mpr hk'])
  have h₆ := bernoulli_gap (k := k) (by omega) hv hu hav (hvu.trans hav).le h₄
  have h₇ := pow_lt_pow_left₀ hav hu.le (show k ≠ 0 by omega)
  have h₈ := hav.trans_le (mul_le_mul_of_nonneg_right ha hv.le)
  rw [mul_pow, h₅] at h₆ h₇
  unfold u v at h₆ h₇ h₈
  have h₉ : (2*m + k + 1)^k < 4*(2*n + k + 1)^k := by exact_mod_cast h₇
  refine ⟨by exact_mod_cast h₈, h₉, ?_⟩
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_sub h₉.le]
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h₆

private lemma radical_le {k a b c p q : ℕ} (hk : 2 ≤ k)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : 0 < p) (hq : 0 < q)
    (hap : a ∣ p^k) (hcq : c ∣ 4*q^k) :
    (a*b*c).primeFactors.prod id ≤ 2*p*q*b := by
  have h₂ : 4 ∣ 2^k := pow_dvd_pow 2 hk
  have ht : a*b*c ∣ (2*p*q*b)^k := by
    rw [show 2*p*q*b = p*b*(2*q) by ring, mul_pow, mul_pow, mul_pow]
    exact mul_dvd_mul (mul_dvd_mul hap (dvd_pow_self b (by omega)))
      (hcq.trans (mul_dvd_mul h₂ dvd_rfl))
  have hs := (Nat.exists_dvd_pow_iff (show a*b*c ≠ 0 by positivity)
    (show 2*p*q*b ≠ 0 by positivity)).mp ⟨k, ht⟩
  apply Nat.le_of_dvd (by positivity)
  exact (prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd _)

private lemma scaled_triple {k p q g : ℕ} (hk : 2 ≤ k)
    (hp : 0 < p) (hq : 0 < q)
    (h₁ : p*g < 2*(q*g)) (h₂ : (p*g)^k < 4*(q*g)^k)
    (h₃ : (q*g)^2 * (4*(q*g)^k - (p*g)^k) < k^2 * (4*(q*g)^k)) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a+b=c ∧ Nat.Coprime a b ∧
      c*g^k ≤ 4*(q*g)^k ∧ (q*g)^2 < k^2*c ∧
      (a*b*c).primeFactors.prod id * g^2 < (2*k)^2*c := by
  rw [mul_pow, mul_pow, ← mul_assoc] at h₂
  have ht : p^k < 4*q^k := Nat.lt_of_mul_lt_mul_right h₂
  let B := 4*q^k - p^k
  have hB : 0 < B := Nat.sub_pos_of_lt ht
  let d := Nat.gcd (p^k) B
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by positivity)
  let a := p^k / d
  let b := B / d
  let c := a+b
  have hda : d ∣ p^k := Nat.gcd_dvd_left _ _
  have hdb : d ∣ B := Nat.gcd_dvd_right _ _
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd (by positivity) hda) hd
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hB hdb) hd
  have hc : 0 < c := by unfold c; positivity
  have hbd : b*d = B := Nat.div_mul_cancel hdb
  have hcd : c*d = 4*q^k := by
    unfold c
    rw [add_mul, hbd, show a*d = p^k from Nat.div_mul_cancel hda]
    exact Nat.add_sub_of_le ht.le
  have hcq : c ∣ 4*q^k := ⟨d,hcd.symm⟩
  have hbc : (q*g)^2*b < k^2*c := by
    apply Nat.lt_of_mul_lt_mul_right (a := d*g^k)
    rw [mul_assoc _ b, ← mul_assoc b d, hbd, mul_assoc _ c, ← mul_assoc c d, hcd]
    unfold B
    rw [Nat.sub_mul, mul_assoc 4, ← mul_pow q g, ← mul_pow p g]
    exact h₃
  refine ⟨a,b,c,ha,hb,rfl,Nat.coprime_div_gcd_div_gcd hd,?_,?_,?_⟩
  · rw [mul_pow, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (by positivity) hcq)
  · exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hb) hbc
  · have hr := radical_le hk ha hb hc hp hq (Nat.div_dvd_of_dvd hda) hcq
    calc
      _ ≤ 2*p*q*b * g^2 := Nat.mul_le_mul_right _ hr
      _ = 2*(p*g)*(q*g)*b := by ring
      _ ≤ 2*(2*(q*g))*(q*g)*b := by gcongr
      _ = 4*((q*g)^2*b) := by ring
      _ < 4*(k^2*c) := Nat.mul_lt_mul_of_pos_left hbc (by decide)
      _ = (2*k)^2*c := by ring

private lemma power_drop {k v g R c : ℕ} (hk : 2 ≤ k) (hg : 0 < g)
    (ht : (2*k)^(k+1)*v ≤ g^(k+1)) (hc : c*g^k ≤ 4*v^k)
    (hr : R*g^2 < (2*k)^2*c) :
    R^(k^2) * c^2 ≤ c^(k^2) := by
  have hl : 4 ≤ (2*k)^k :=
    le_trans (by omega : 4 ≤ 2*k) (Nat.le_self_pow (by omega) _)
  have hu : (2*k)^(k^2) * c ≤ g^(k^2) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hg (n := k))
    calc
      _ = (2*k)^(k^2) * (c*g^k) := by ring
      _ ≤ (2*k)^(k^2) * ((2*k)^k * v^k) :=
        Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_right _ hl))
      _ = ((2*k)^(k+1)*v)^k := by
        rw [mul_pow _ v, ← pow_mul, ← mul_assoc, ← pow_add, show k^2+k = (k+1)*k by ring]
      _ ≤ (g^(k+1))^k := Nat.pow_le_pow_left ht _
      _ = _ := by rw [← pow_mul, ← pow_add]; ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (g^2)^(k^2) by positivity)
  calc
    _ = (R*g^2)^(k^2)*c^2 := by rw [mul_pow R]; ring
    _ ≤ ((2*k)^2*c)^(k^2)*c^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr.le _)
    _ = c^(k^2)*((2*k)^(k^2)*c)^2 := by
      rw [mul_pow, mul_pow _ c, ← pow_mul, ← pow_mul, mul_comm (2 : ℕ) (k^2)]
      ring
    _ ≤ c^(k^2)*(g^(k^2))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
    _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm (k^2) 2]

/-- Every solution gives a primitive abc triple. A large common divisor of
the two doubled centers forces a corresponding drop in the radical. -/
theorem four_radical {k n m : ℕ} (hk : 2 ≤ k) (hm : m ≥ n + k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m + i)) / (∏ i ∈ Icc 1 k, (n + i))) :
    let v := 2*n + k + 1
    let g := Nat.gcd (2*m + k + 1) v
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a+b=c ∧ Nat.Coprime a b ∧ v < c ∧
      c*g^k ≤ 4*v^k ∧ v^2 < k^2*c ∧
      (a*b*c).primeFactors.prod id * g^2 < (2*k)^2*c ∧
      ((2*k)^(k+1)*v ≤ g^(k+1) →
        ((a*b*c).primeFactors.prod id)^(k^2) * c^2 ≤ c^(k^2)) := by
  intro v g
  let u := 2*m + k + 1
  have hv : 0 < v := Nat.succ_pos _
  have hu : 0 < u := Nat.succ_pos _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  obtain ⟨h₁, h₂, h₃⟩ := center_power hk hm h
  have hp := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left u v)) hg
  have hq := Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_right u v)) hg
  have ht := scaled_triple hk hp hq (g := g)
  rw [Nat.div_mul_cancel (show g ∣ u from Nat.gcd_dvd_left u v),
    Nat.div_mul_cancel (show g ∣ v from Nat.gcd_dvd_right u v)] at ht
  obtain ⟨a,b,c,ha,hb,hab,hco,hc,hv₂,hr⟩ := ht h₁ h₂ h₃
  have hvk : k^2 < v := four_center hk hm h
  have hvc : v < c := by
    by_contra! hle
    exact (not_lt.mpr (by rw [sq v]; exact Nat.mul_le_mul hvk.le hle)) hv₂
  exact ⟨a,b,c,ha,hb,hab,hco,hvc,hc,hv₂,hr, fun h' => power_drop hk hg h' hc hr⟩

/-- The exact interface needed from the external logarithmic abc estimate.
The estimate is a hypothesis here, so no external axioms are introduced. -/
theorem four_log_cutoff {k n m : ℕ} (hk : 3 ≤ k) (hm : m ≥ n + k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m + i)) / (∏ i ∈ Icc 1 k, (n + i)))
    {B : ℝ → ℕ}
    (bound : ∀ η : ℝ, 0 < η → η < 1 / 2 →
      ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → Nat.Coprime a b →
      (B η : ℝ) ≤ Real.log c →
        (1-η) * Real.log c < Real.log ((a*b*c).primeFactors.prod id : ℕ)) :
    let v := 2*n + k + 1
    let g := Nat.gcd (2*m + k + 1) v
    (2*k)^(k+1)*v ≤ g^(k+1) → Real.log v < B (2 / (k : ℝ)^2) := by
  intro v g hgv
  obtain ⟨a,b,c,ha,hb,he,hco,hvc,_,_,_,hd⟩ := four_radical (by omega : 2 ≤ k) hm h
  let R := (a*b*c).primeFactors.prod id
  have hr : 0 < R := by
    apply prod_pos
    exact fun i hi => (Nat.mem_primeFactors.mp hi).1.pos
  have hv : 0 < v := Nat.succ_pos _
  have hc : 0 < c := hv.trans hvc
  have hr' : (0 : ℝ) < R := by exact_mod_cast hr
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hd' : (R : ℝ)^(k^2) * (c : ℝ)^2 ≤ (c : ℝ)^(k^2) := by exact_mod_cast hd hgv
  have hs := Real.log_le_log (by positivity) hd'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hs
  push_cast at hs
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₂ : (0 : ℝ) < (k : ℝ)^2 := by positivity
  have hlt : 2 / (k : ℝ)^2 < 1 / 2 := by rw [div_lt_iff₀ hk₂]; nlinarith
  by_contra! hlarge
  have hbc := hlarge.trans (Real.log_lt_log (by exact_mod_cast hv : (0 : ℝ) < v)
    (by exact_mod_cast hvc : (v : ℝ) < c)).le
  have hrb : (1-2/(k : ℝ)^2)*Real.log c < Real.log R :=
    bound _ (by positivity) hlt a b c ha hb he hco hbc
  field_simp at hrb
  nlinarith

end Erdos686

