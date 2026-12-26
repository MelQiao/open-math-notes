import Erdos686.Radical
import Erdos686.OddKernel

/-!
# A lower bound on the gcd of the centers for odd lengths

The arithmetic and approximation statements are unconditional.
Only the final implication uses an explicitly quantified abc estimate.
-/

noncomputable section
open Finset
namespace Erdos686
namespace OddLength

private lemma denominator_dvd {k x y : ℕ} (ho : Odd k)
    (he : (F k).eval (y:ℤ) = 4 * (F k).eval (x:ℤ)) (hy : 0 < y) :
    (↑(x / Nat.gcd y x) : ℤ) ∣ (U k).eval y := by
  let g := Nat.gcd y x
  let p := y / g
  let q := x / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hy
  have hgp : g * p = y := Nat.mul_div_cancel' (Nat.gcd_dvd_left y x)
  have hgq : g * q = x := Nat.mul_div_cancel' (Nat.gcd_dvd_right y x)
  have hc : IsCoprime (q:ℤ) (p:ℤ) := (Nat.coprime_div_gcd_div_gcd hg).symm.isCoprime
  rw [factor ho, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_X] at he
  apply hc.dvd_of_dvd_mul_left
  apply (mul_dvd_mul_iff_left (by positivity : (g:ℤ) ≠ 0)).mp
  rw [← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, hgq, hgp, he]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

private lemma approximation {k n m : ℕ} (hk : 2 ≤ k) (hm : m ≥ n+k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m+i)) / (∏ i ∈ Icc 1 k, (n+i))) :
    let x := 2*n+k+1
    let y := 2*m+k+1
    let a := (4:ℝ) ^ (k:ℝ)⁻¹
    y ≤ 2*x ∧ |a| ≤ 2 ∧ a^k = 4 ∧ x * |(y:ℝ)/x - a| ≤ k := by
  intro x y a
  obtain ⟨_,h₁,h₂,_⟩ := four_interval hk hm h
  obtain ⟨_,h₃,_⟩ := four_error hk hm h
  have hx : 1 ≤ x := Nat.succ_pos _
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  have ha : 0 < a := by unfold a; positivity
  have hya : (y:ℝ)/x < a := by
    simpa only [x,y,a,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using h₁
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ha' : a ≤ 2 :=
    h₂.trans (by linarith [(div_le_one (by linarith : (0:ℝ) < k)).mpr hk'])
  have hb : (x:ℝ)*(a*x-y) < k := by
    simpa only [x,y,a,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using h₃
  refine ⟨?_, by rw [abs_of_pos ha]; exact ha',
    Real.rpow_inv_natCast_pow (by norm_num) (by omega), ?_⟩
  · exact_mod_cast (div_le_iff₀ (by positivity : (0:ℝ) < x)).mp (hya.le.trans ha')
  · rw [abs_of_neg (sub_neg.mpr hya), neg_sub, mul_sub,
      mul_div_cancel₀ _ (by positivity : (x:ℝ) ≠ 0),
      mul_comm (x:ℝ) a]
    exact (le_mul_of_one_le_left (sub_nonneg.mpr
      ((div_le_iff₀ (by positivity : (0:ℝ) < x)).mp hya.le)) hx').trans hb.le

private lemma cancel {x g s N D : ℕ} (hx : 0 < x) (hg : g ∣ x) (hs : s ≤ N)
    (h : (x/g)^N ≤ D * x^(N-s)) : x^s ≤ D * g^N := by
  apply (Nat.mul_le_mul_right_iff (pow_pos hx (N-s))).mp
  calc
    _ = x^N := by rw [← pow_add, Nat.add_sub_of_le hs]
    _ = (x/g)^N * g^N := by rw [← mul_pow, Nat.div_mul_cancel hg]
    _ ≤ D * x^(N-s) * g^N := Nat.mul_le_mul_right _ h
    _ = _ := by ring

end OddLength
open OddLength

/-- A family of unconditional estimates for the gcd of the two doubled centers. -/
theorem four_odd_power {k n m s N : ℕ} (hk : 3 ≤ k) (ho : Odd k) (hm : m ≥ n+k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m+i)) / (∏ i ∈ Icc 1 k, (n+i)))
    (hd : (s+k)*k < N) :
    let x := 2*n+k+1
    let g := Nat.gcd (2*m+k+1) x
    safe k N (height k N) < x → x^s ≤ size k N (height k N) * g^N := by
  intro x g hx
  obtain ⟨hy,ha,he',herr⟩ := approximation (by omega : 2 ≤ k) hm h
  have hs : s ≤ N := by
    have := Nat.le_mul_of_pos_right (s+k) (by omega : 0 < k)
    omega
  have hg : g ∣ x := Nat.gcd_dvd_right _ _
  have hq : (↑(x/g):ℤ) ∣ (x:ℤ) := by exact_mod_cast Nat.div_dvd_of_dvd hg
  have he := centered_eq h
  exact cancel (Nat.succ_pos _) hg hs (denominator_le hk ho hd he hq
    (denominator_dvd ho he (Nat.succ_pos _)) hx hy ha he' herr)

namespace OddLength

def order (k : ℕ) := (k^2+2+k)*k+1

def threshold (k : ℕ) :=
  let N := order k
  let A := height k N
  max (safe k N A) ((size k N A)^(k+1) * ((2*k)^(k+1))^N)

private lemma amplify {k x g D : ℕ} (hx : 0 < x)
    (h : x^(k^2+2) ≤ D * g^order k)
    (h' : D^(k+1) * ((2*k)^(k+1))^order k < x) :
    (2*k)^(k+1)*x ≤ g^(k+1) := by
  by_contra! hg
  apply (not_le.mpr h')
  apply (Nat.mul_le_mul_right_iff (pow_pos hx (order k))).mp
  calc
    x * x^order k = (x^(k^2+2))^(k+1) := by
      rw [← pow_succ', ← pow_mul, show order k + 1 = (k^2+2)*(k+1) by unfold order; ring]
    _ ≤ (D * g^order k)^(k+1) := Nat.pow_le_pow_left h _
    _ = D^(k+1) * (g^(k+1))^order k := by rw [mul_pow, ← pow_mul, Nat.mul_comm (order k), pow_mul]
    _ ≤ D^(k+1) * ((2*k)^(k+1)*x)^order k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg.le _)
    _ = _ := by rw [mul_pow, mul_assoc]

end OddLength

/-- Beyond a computable threshold, the centers share a sufficiently large factor
to apply the power saving on the radical. No abc assumption is needed here. -/
theorem four_odd_gcd {k n m : ℕ} (hk : 3 ≤ k) (ho : Odd k) (hm : m ≥ n+k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m+i)) / (∏ i ∈ Icc 1 k, (n+i))) :
    let x := 2*n+k+1
    let g := Nat.gcd (2*m+k+1) x
    threshold k < x → (2*k)^(k+1)*x ≤ g^(k+1) := by
  intro x g hx
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hx
  exact amplify (Nat.succ_pos _) (four_odd_power hk ho hm h
    (s := k^2+2) (N := order k) (Nat.lt_succ_self _) h₁) h₂

/-- Either the doubled center is bounded by the explicit elementary threshold,
or the external logarithmic abc estimate bounds it. -/
theorem four_odd_log {k n m : ℕ} (hk : 3 ≤ k) (ho : Odd k) (hm : m ≥ n + k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m+i)) / (∏ i ∈ Icc 1 k, (n+i)))
    {B : ℝ → ℕ}
    (bound : ∀ η : ℝ, 0 < η → η < 1 / 2 →
      ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → Nat.Coprime a b →
      (B η : ℝ) ≤ Real.log c →
        (1-η) * Real.log c < Real.log ((a*b*c).primeFactors.prod id : ℕ)) :
    let x := 2*n+k+1
    x ≤ threshold k ∨ Real.log x < B (2 / (k : ℝ)^2) := by
  intro x
  exact or_iff_not_imp_left.mpr (fun hx =>
    four_log_cutoff hk hm h bound (four_odd_gcd hk ho hm h (lt_of_not_ge hx)))

end Erdos686
