import AffineLarge
import AffineCycle

/-! # Exhaustion of both allocations of the leading prime power -/

namespace DecimalFixedPoint.Affine

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " /ₙ " => Nat.div

variable {p u M A l m C J K d x y z j k a B : ℕ}

def Found (p u M l m C J K : ℕ) : Prop :=
  ∃ d x y z : ℕ, 1 ≤ d ∧ Shape l m C d x y z ∧
    (Balance d (K*x) ((M+100)*y) (M*(M*J)^d*z) ∨
      (d ∣ u ∧ Balance d (M*p^(u/d)*K*x) ((M+100)*y) (J^d*z)))

theorem split_false (hp : 0 < p) (hu : 1 ≤ u)
    (hm : 100*A+100 < M) (hj : 1 ≤ J) (hk : 1 ≤ K) (hk' : K ≤ A)
    (hmo : M%2=1) (hjo : J%2=1)
    (hl : 2 ≤ l) (hl' : l ≤ 5) (hn : 2 ≤ m) (hn' : m ≤ 5) (hc : 2^C ≤ A)
    (hf : Found p u M l m C J K) : splitCase p u M l m C J K = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [splitCase,Nat.add_eq,Nat.mul_eq,Nat.pow_eq,rawMod,rawDiv,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  obtain ⟨d,x,y,z,hd,hs,hb⟩ := hf
  have hl0 : 0 < l := by omega
  have hn0 : 0 < m := by omega
  have h0 : 0 < M := by omega
  rcases hb with hb | ⟨hu',hb⟩
  · by_cases he : d=1
    · subst d
      rw [pow_one] at hb
      rw [fixed_false hl0 hn0 hk (by omega) (by positivity) hs hb] at h1
      contradiction
    by_cases he' : d=2
    · subst d
      rw [pow_two,← mul_assoc M] at hb
      rw [fixed_false hl0 hn0 hk (by omega) (by positivity) hs hb] at h2
      contradiction
    obtain ⟨rfl,rfl,hy,hdo,hy'⟩ :=
      large_shape hm hj hk' hmo hjo hl hl' hn hn' hc (by omega) hs hb
    rw [mul_one,mul_one] at hb
    by_cases hc' : C=0
    · subst C
      obtain ⟨_,i,hi⟩ := hy
      simp only [Nat.zero_div,mul_zero,pow_zero,one_mul] at hi
      subst y
      have hi' : 1 ≤ i := by
        by_contra! hle
        rw [show i=0 by omega] at hy'
        omega
      have ht : K+M*(M*J)^d=(M+100)*10^i :=
        (hb.resolve_left (fun h => by have := h.1;omega)).2
      rw [Nat.beq_refl,Bool.cond_true,cycle_false hdo hi' ht] at h3
      contradiction
    rw [beq_false hc',Bool.cond_false] at h3
    have ht := every_at h3 hd
      (le_trans (Nat.le_succ _) (Nat.le_of_dvd (by omega) hy.1))
    simp only [ble_false (by omega : 2 < d),Nat.mod_eq_zero_of_dvd hy.1,Nat.beq_refl,
      onlyY_false hn0 (by omega) hy hb] at ht
    contradiction
  have ht := every_at h4 hd (Nat.le_of_dvd hu hu')
  rw [Nat.mod_eq_zero_of_dvd hu',Nat.beq_refl,fixed_false hl0 hn0
    (by positivity) (by positivity) (by positivity) hs hb] at ht
  contradiction

private theorem test_at (h : splitCase p u M l m C J K = false)
    (hj : 0 < J) (hk : 0 < K) (hb : B=J*K) :
    (J ≤ K ∧ testBoth p u M l m C B J = false) ∨
    (K ≤ J ∧ testBoth p u M l m C B K = false) := by
  rcases le_total J K with h'|h'
  · left
    refine ⟨h',?_⟩
    rw [testBoth,hb,rawMod,Nat.mul_mod_right,Nat.beq_refl,Bool.cond_true,rawDiv,
      Nat.mul_div_cancel_left K hj]
    simp only [h,Bool.false_and]
  right
  refine ⟨h',?_⟩
  rw [testBoth,hb,rawMod,Nat.mul_mod_left,Nat.beq_refl,Bool.cond_true,rawDiv,
    Nat.mul_div_cancel J hk]
  simp only [h,Bool.and_false]

private theorem divisors_step (p u M l m C B k a : ℕ) :
    divisors p u M l m C B (k+1) a =
      bif Nat.ble (B +ₙ 1) (a *ₙ a) then true else
        divisors p u M l m C B k a && divisors p u M l m C B k (a +ₙ Nat.pow 2 k) := rfl

private theorem divisors_false (h : testBoth p u M l m C B j = false)
    (hj : j*j ≤ B) (ha : a ≤ j) (hk : j < a+2^k) :
    divisors p u M l m C B k a = false := by
  induction k generalizing a with
  | zero =>
    rw [show a=j by omega]
    exact h
  | succ k ih =>
    have := (Nat.mul_le_mul ha ha).trans hj
    simp only [divisors_step,Nat.mul_eq,Nat.add_eq,Nat.pow_eq,
      ble_false (by omega : a*a < B+1),Bool.cond_false]
    by_cases hc : j < a+2^k
    · rw [ih ha hc,Bool.false_and]
    rw [pow_succ] at hk
    rw [ih (a:=a+2^k) (by omega) (by omega),Bool.and_false]

theorem divisors_fail (h : splitCase p u M l m C J K = false)
    (hj : 0 < J) (hk : 0 < K) (hb : B=J*K) (hb' : B ≤ 1048576) :
    divisors p u M l m C B 10 1 = false := by
  have hi {t : ℕ} (ht : t*t ≤ B) : t < 1+2^10 := by
    by_contra! h'
    have := Nat.mul_le_mul h' h'
    omega
  rcases test_at h hj hk hb with ⟨he,hf⟩ | ⟨he,hf⟩
  · have hh := (Nat.mul_le_mul_left J he).trans hb.ge
    exact divisors_false hf hh hj (hi hh)
  have hh := (Nat.mul_le_mul_right K he).trans hb.ge
  exact divisors_false hf hh hk (hi hh)

end DecimalFixedPoint.Affine
