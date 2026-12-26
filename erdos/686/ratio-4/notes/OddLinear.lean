import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.FieldTheory.KummerExtension

/-!
# Small integral combinations and the leading form at infinity

For odd k a nonzero combination of 1, a, ..., a^(k-1), where a^k = 4,
has a quantitative lower bound. A second use of Siegel's lemma finds
a multiplier whose product with the combination is a nonzero integer.
-/

noncomputable section
open Finset
namespace Erdos686.OddLength

attribute [local instance] Matrix.seminormedAddCommGroup

lemma small_kernel {I J : Type} [Fintype I] [Fintype J] (A : I → J → ℤ)
    {B : ℕ} (hb : 1 ≤ B) (ha : ∀ i j, |A i j| ≤ (B : ℤ))
    (h0 : 0 < Fintype.card I) (hlt : Fintype.card I < Fintype.card J) :
    ∃ b : J → ℤ, b ≠ 0 ∧ (∀ i, ∑ j, A i j * b j = 0) ∧
      ∀ j, |b j| ≤ (↑(Fintype.card J * B) : ℤ) ^ Fintype.card J := by
  let M : Matrix I J ℤ := Matrix.of A
  have hn : ‖M‖ ≤ (B:ℝ) := by
    apply (Matrix.norm_le_iff (by positivity)).mpr
    intro i j
    rw [Int.norm_eq_abs]
    exact_mod_cast ha i j
  obtain ⟨b, hne, hz, hu⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le M hlt h0
  refine ⟨b, hne, (fun i => congrFun hz i), fun j => ?_⟩
  have h₁ : (Fintype.card I : ℝ) + 1 ≤ Fintype.card J := by exact_mod_cast hlt
  have h₂ : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast (h0.trans hlt)
  have he : (Fintype.card I : ℝ) / (Fintype.card J - (Fintype.card I:ℝ)) ≤ Fintype.card J := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith
  have hv : (1:ℝ) ≤ Fintype.card J * max 1 ‖M‖ :=
    one_le_mul_of_one_le_of_one_le h₂ (le_max_left _ _)
  have ha' := (norm_le_pi_norm b j).trans (hu.trans (Real.rpow_le_rpow_of_exponent_le hv he))
  rw [Int.norm_eq_abs, Real.rpow_natCast] at ha'
  have hx := max_le (by exact_mod_cast hb : (1:ℝ) ≤ B) hn
  have hh := ha'.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) (Fintype.card J))) (Fintype.card J))
  exact_mod_cast hh

private lemma irreducible {k : ℕ} (ho : Odd k) :
    Irreducible (Polynomial.X ^ k - Polynomial.C (4:ℚ)) := by
  apply X_pow_sub_C_irreducible_of_odd ho
  intro p hp hd b he
  have hp' : 3 ≤ p := by
    have hn : p ≠ 2 := by
      obtain ⟨_,_⟩ := ho
      rintro rfl
      omega
    have := hp.two_le
    omega
  have h := congrArg Rat.num he
  rw [Rat.num_pow, Rat.num_ofNat] at h
  have ht : b.num.natAbs ^ p = 4 := by rw [← Int.natAbs_pow, h]; rfl
  by_cases hs : b.num.natAbs ≤ 1
  · have := Nat.pow_le_pow_left hs p
    rw [one_pow] at this
    omega
  · have := (Nat.pow_le_pow_left (by omega : 2 ≤ b.num.natAbs) 3).trans
      (Nat.pow_le_pow_right (by omega : 0 < b.num.natAbs) hp')
    omega

def form {k : ℕ} (c : Fin k → ℤ) (a : ℝ) := ∑ j, (c j : ℝ) * a ^ j.val

private lemma form_ne {k : ℕ} {a : ℝ} (ho : Odd k) (ha : a^k = 4)
    {c : Fin k → ℤ} (hc : c ≠ 0) : form c a ≠ 0 := by
  have eq : (Polynomial.X ^ k - Polynomial.C (4:ℚ)) = minpoly ℚ a := by
    apply minpoly.eq_of_irreducible_of_monic (irreducible ho)
    · simp [ha]
    · exact Polynomial.monic_X_pow_sub_C _ (by obtain ⟨_,_⟩ := ho; omega)
  have hl : LinearIndependent ℚ (fun i : Fin k => a ^ i.val) := by
    have h := linearIndependent_pow (K := ℚ) a
    rw [← eq, Polynomial.natDegree_X_pow_sub_C] at h
    exact h
  intro h
  have hm : ∑ i, (c i : ℚ) • a ^ i.val = 0 := by
    simpa only [Rat.smul_def, Rat.cast_intCast, form] using h
  apply hc
  ext i
  exact_mod_cast (Fintype.linearIndependent_iff.mp hl (fun j => (c j : ℚ)) hm i)

private def entry {k : ℕ} (c : Fin k → ℤ) (r : ℕ) (i : Fin k) : ℤ :=
  ∑ j : Fin k, if (i.val+j.val)%k = r then
    (if k ≤ i.val+j.val then 4 else 1) * c j else 0

private lemma entry_bound {k A : ℕ} (c : Fin k → ℤ) (ha : ∀ j, |c j| ≤ (A:ℤ))
    (r : ℕ) (i : Fin k) : |entry c r i| ≤ (↑(k*(4*A)) : ℤ) := by
  unfold entry
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _ : Fin k, (4:ℤ)*A := by
      apply sum_le_sum
      intro j _
      split_ifs <;> norm_num [abs_mul] <;>
        linarith only [ha j, abs_nonneg (c j), Int.natCast_nonneg A]
    _ = _ := by simp

private lemma rotated {k : ℕ} {a : ℝ} (ha : a^k = 4) (c : Fin k → ℤ) (i : Fin k) :
    (∑ r : Fin k, (entry c r.val i : ℝ) * a^r.val) = a^i.val * form c a := by
  unfold entry form
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_zero, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  let r : Fin k := ⟨(i.val+j.val)%k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  rw [sum_eq_single r]
  · rw [if_pos (show (i.val+j.val)%k = r.val from rfl)]
    by_cases he : k ≤ i.val+j.val
    · have hu : i.val+j.val-k < k := by omega
      have hpow : a^(i.val+j.val) = a^r.val * 4 := by
        dsimp [r]
        rw [Nat.mod_eq_sub_mod he, Nat.mod_eq_of_lt hu, ← ha, ← pow_add, Nat.sub_add_cancel he]
      rw [if_pos he, Int.cast_mul, Int.cast_ofNat]
      rw [mul_left_comm, ← pow_add, hpow]
      ring
    · simp only [if_neg he, Int.cast_mul, Int.cast_one, r, Nat.mod_eq_of_lt (not_le.mp he), pow_add]
      ring
  · intro z _ hz
    have he : (i.val+j.val)%k ≠ z.val := fun h => hz (Fin.ext h.symm)
    rw [if_neg he, zero_mul]
  · simp

private lemma product_formula {k : ℕ} {a : ℝ} (ha : a^k = 4) (b c : Fin k → ℤ) :
    form b a * form c a =
      ∑ r : Fin k, (↑(∑ i, entry c r.val i * b i) : ℝ) * a^r.val := by
  simp only [Int.cast_sum, Int.cast_mul, sum_mul]
  rw [sum_comm]
  unfold form
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc, ← show form c a = ∑ j, (c j : ℝ) * a^j.val from rfl, ← rotated ha c i, mul_sum]
  exact sum_congr rfl (fun r _ => by ring)

/-- A denominator-free lower bound for an integral linear form. -/
def formBound (k A : ℕ) := k * ((k * (k*(4*A))) ^ k * 2 ^ k)

lemma form_lower {k A : ℕ} {a : ℝ} (hk : 3 ≤ k) (ho : Odd k)
    (ha : a ^ k = 4) (ha' : |a| ≤ 2) (hA : 0 < A) (c : Fin k → ℤ)
    (hc : c ≠ 0) (hu : ∀ j, |c j| ≤ (A:ℤ)) :
    1 ≤ (formBound k A : ℝ) * |form c a| := by
  have hp : 0 < k := by omega
  let R := fun (r : Fin (k-1)) => entry c (r.val+1)
  obtain ⟨b,hb,hz,hB⟩ := small_kernel R
    (by positivity : 0 < k*(4*A)) (fun r => entry_bound c hu (r.val+1))
    (by simp; omega) (by simp; omega)
  let o : Fin k := ⟨0,hp⟩
  let z : ℤ := ∑ i, entry c 0 i * b i
  have he : form b a * form c a = z := by
    rw [product_formula ha, sum_eq_single o]
    · simp [z, o]
    · intro r _ hr
      have he : r.val ≠ 0 := fun h => hr (Fin.ext h)
      let r' : Fin (k-1) := ⟨r.val-1, by omega⟩
      have h := hz r'
      dsimp [r',R] at h
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r.val)] at h
      rw [h, Int.cast_zero, zero_mul]
    · simp
  have hz' : z ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at he
    exact mul_ne_zero (form_ne ho ha hb) (form_ne ho ha hc) he
  have h₁ : (1:ℝ) ≤ |form b a| * |form c a| := by
    rw [← abs_mul, he]
    exact_mod_cast (show (1:ℤ) ≤ |z| by have := abs_pos.mpr hz'; omega)
  refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _ : Fin k, ((↑(k * (k*(4*A))) : ℝ) ^ k * 2 ^ k) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_pow]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · specialize hB i
        rw [Fintype.card_fin] at hB
        exact_mod_cast hB
      · exact (pow_le_pow_left₀ (abs_nonneg _) ha' _).trans
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) i.isLt.le)
    _ = _ := by simp [formBound]

end Erdos686.OddLength
