import AffineDivide

/-! # The digit test rules out every rational root, including nonprimitive inputs -/

namespace DecimalFixedPoint.Affine

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " /ₙ " => Nat.div

variable {l m d C M A i j p w u v a b k t B : ℕ}

private theorem remove_step (b : ℕ) (next : ℕ → ℕ → Bool) (k i A : ℕ) :
    remove b next (k+1) i A =
      bif Nat.beq (A %ₙ b) 0 then remove b next k (i +ₙ 1) (A /ₙ b) else next i A := rfl

private theorem remove_false {next : ℕ → ℕ → Bool} (hb : 0 < b)
    (hn : ¬ b ∣ B) (ha : a=b^t*B) (hf : next (i+t) B = false) :
    remove b next k i a = false := by
  subst a
  induction k generalizing i t with
  | zero => rfl
  | succ k ih =>
    rw [remove_step,rawMod]
    cases t with
    | zero =>
      rw [pow_zero,one_mul,beq_false (mt Nat.dvd_of_mod_eq_zero hn),Bool.cond_false]
      exact hf
    | succ t =>
      rw [pow_succ',mul_assoc,Nat.mul_mod_right,Nat.beq_refl,Bool.cond_true,rawDiv,
        Nat.mul_div_cancel_left _ hb,Nat.add_eq]
      exact ih (by rwa [show i+1+t=i+(t+1) by omega])

private theorem initial_false
    (ha : 0 < A) (hs : stripped p w M (A.factorization 2) (A.factorization 5) (core A) = false) :
    initial p w M A = false := by
  have hg := good_core ha
  have ht : ¬ 2 ∣ 5^A.factorization 5*core A := by
    intro h
    exact (by decide : ¬2 ∣ 5)
      (Nat.prime_two.dvd_of_dvd_pow ((Nat.prime_two.dvd_mul.mp h).resolve_right hg.1))
  have he : A=2^A.factorization 2*(5^A.factorization 5*core A) :=
    (core_rep A).trans (by ring)
  rw [initial]
  apply remove_false (by decide) ht he
  apply remove_false (by decide) hg.2 rfl
  simpa only [zero_add] using hs

private theorem divisors_exclude (hlm : Axes l m) (hp : p.Prime) (hw : 1 ≤ w)
    (hm : M=p^w) (ha : 0 < A) (hg : Good M) (hM : 100*A+100 < M)
    (hc : A.factorization l=A.factorization m+C) (hb : core A ≤ 1048576)
    (hd : 1 ≤ d) (hu : 0 < u) (hv : 0 < v) (huv : u.Coprime v) (h : Root M A d i j u v) :
    divisors p w M l m C (core A) 10 1 = false := by
  obtain ⟨J,K,hk,hf⟩ := produce hlm hp hm ha hg hd hc hu hv huv h
  have hc' := core_pos ha
  have ht := Nat.le_of_dvd ha (core_dvd A)
  have hj' := (good_core ha).1
  rw [hk] at hc' ht hj'
  have hJ : 1 ≤ J := by
    by_contra! h₀
    rw [show J=0 by omega,zero_mul] at hc'
    omega
  have hK : 1 ≤ K := by
    by_contra! h₀
    rw [show K=0 by omega,mul_zero] at hc'
    omega
  have hl := hlm.prime.1.two_le
  have hn := hlm.prime.2.two_le
  have h2 : 2^C ≤ A := by
    apply (Nat.pow_le_pow_left hl _).trans
    exact (Nat.pow_le_pow_right (by omega) (by omega : C ≤ A.factorization l)).trans
      (Nat.ordProj_le l ha.ne')
  have hJ' : J%2=1 := by
    have : ¬2 ∣ J := fun h₀ => hj' (dvd_mul_of_dvd_left h₀ _)
    omega
  have hK' := (Nat.le_mul_of_pos_left K hJ).trans ht
  have hl' : l ≤ 5 := by rcases hlm with hh|hh <;> omega
  have hn' : m ≤ 5 := by rcases hlm with hh|hh <;> omega
  exact divisors_fail (split_false hp.pos hw hM hJ hK hK' hg.odd hJ' hl hl' hn hn' h2 hf)
    hJ hK hk hb

theorem free_of_initial (hp : p.Prime) (hw : 1 ≤ w) (hm : M=p^w) (ha : 0 < A)
    (hg : Good M) (hM : 100*A+100 < M) (h : initial p w M A=true) :
    Free M A := by
  apply coprime_free
  intro d i j u v hd hu hv huv hr
  apply Bool.false_ne_true
  refine (initial_false ha ?_).symm.trans h
  apply Bool.eq_false_iff.mpr
  intro hs
  simp only [stripped,Bool.and_eq_true,Nat.ble_eq,Bool.cond_eq_ite,Nat.sub_eq] at hs
  obtain ⟨hb,hs⟩ := hs
  split at hs
  · exact Bool.false_ne_true ((divisors_exclude (by left;trivial : Axes 2 5)
      hp hw hm ha hg hM (by omega) hb hd hu hv huv hr).symm.trans hs)
  exact Bool.false_ne_true ((divisors_exclude (by right;trivial : Axes 5 2)
    hp hw hm ha hg hM (by omega) hb hd hu hv huv hr).symm.trans hs)

end DecimalFixedPoint.Affine
