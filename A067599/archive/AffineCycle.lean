import AffinePaths

/-! # The one cyclic test that replaces infinitely many possible slopes -/

namespace DecimalFixedPoint.Affine

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " /ₙ " => Nat.div

variable {n i j d M J K g : ℕ}

private theorem every_step (test : ℕ → Bool) (n : ℕ) :
    every test (n+1) = (test (n +ₙ 1) && every test n) := rfl

theorem every_at {test : ℕ → Bool} (h : every test n = true) (hi : 1 ≤ i)
    (hn : i ≤ n) : test i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [every_step,Nat.add_eq,Bool.and_eq_true] at h
    rcases hn.eq_or_lt with he | he
    · exact he.symm ▸ h.1
    exact ih h.2 (by omega)

private theorem residue (hg : g^121 % modulus = g % modulus) (hn : 1 ≤ n) :
    ∃ j, 1 ≤ j ∧ j ≤ 120 ∧ j%2=n%2 ∧ g^n ≡ g^j [MOD modulus] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 120
    · exact ⟨n,hn,hs,rfl,Nat.ModEq.refl _⟩
    obtain ⟨j,hj,hj',hpar,hmod⟩ := ih (n-120) (by omega) (by omega)
    refine ⟨j,hj,hj',by omega, Nat.ModEq.trans ?_ hmod⟩
    have ha : g^121 ≡ g^1 [MOD modulus] := by rw [pow_one];exact hg
    have hb := ha.mul_left (g^(n-121))
    rwa [← pow_add,← pow_add,show n-121+121=n by omega,show n-121+1=n-120 by omega] at hb

theorem cycle_false (hd : d%2=1) (hj : 1 ≤ j)
    (he : K+M*(M*J)^d=(M+100)*10^j) : cycle M J K = false := by
  refine Bool.eq_false_iff.mpr ?_
  intro h
  simp only [cycle,Nat.pow_eq,Nat.mul_eq,Nat.add_eq,rawMod,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨u,hu,hu',ho,hm⟩ := residue (n:=d) h.1 (by omega)
  obtain ⟨v,hv,hv',_,hn⟩ := residue (g:=10) (by decide +kernel) hj
  let a := (u+1)/2
  have ht := every_at h.2 (by unfold a; omega : 1 ≤ a) (by unfold a;omega)
  have hb := every_at ht hv hv'
  have hr := (hm.mul_left M).add_left K
  rw [he] at hr
  have hx := hr.symm.trans (hn.mul_left (M+100))
  simp only [Nat.sub_eq,show 2*a-1=u by unfold a;omega, Bool.not_eq_true'] at hb
  exact Bool.false_ne_true (hb.symm.trans (Nat.beq_eq.mpr hx))

end DecimalFixedPoint.Affine
