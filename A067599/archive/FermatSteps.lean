import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Decide

/-!
# Checking a Fermat witness in decimal steps

If b*q = a*10^d+1 and q is an odd prime then
2^(a*10^d) = 2^(b-1) modulo q. Each decimal step is four modular
products. Chunk endpoints are computed by a tactic and every chunk
equality is checked by the kernel.
-/

namespace DecimalFixedPoint.DecimalFermat

def tenth (q x : ℕ) : ℕ :=
  ((((x^2 % q)^2 % q)*x % q)^2 % q)

def run (q x : ℕ) : ℕ → ℕ
  | 0 => x
  | d+1 => tenth q (run q x d)

private theorem tenth_spec (q x : ℕ) : tenth q x = x^10 % q := by
  have h₂ := (Nat.mod_modEq (x^2) q).pow 2
  have h₄ := (Nat.mod_modEq ((x^2 % q)^2) q).trans h₂
  have h₅ := (Nat.mod_modEq _ q).trans (h₄.mul_right x)
  have h₁₀ := h₅.pow 2
  rw [show ((x^2)^2*x)^2 = x^10 by ring] at h₁₀
  exact h₁₀

theorem run_spec (q a d : ℕ) : run q (2^a % q) d = 2^(a*10^d) % q := by
  induction d with
  | zero => simp [run]
  | succ d ih =>
    rw [run,tenth_spec,ih,← Nat.pow_mod,← pow_mul,pow_succ 10 d,mul_assoc]

theorem excludes (a b d q : ℕ) (h : 1 ≤ b ∧ 2 < q ∧ b*q = a*10^d+1)
    (hf : run q (2^a % q) d ≠ 2^(b-1) % q) : ¬ q.Prime := by
  intro hp
  have hc : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro hd
    have := hp.eq_one_or_self_of_dvd _ hd
    omega)
  have hpow := (Nat.ModEq.pow_card_sub_one_eq_one hp hc).pow b
  have hmul := hpow.mul_right (2^(b-1))
  have he : (q-1)*b+(b-1) = a*10^d := by
    rw [Nat.sub_mul, one_mul, mul_comm q b,h.2.2]
    have ht := Nat.le_mul_of_pos_right b (show 0 < q by omega)
    omega
  rw [← pow_mul, ← pow_add, he, one_pow, one_mul] at hmul
  exact hf ((run_spec q a d).trans hmul)

private theorem append (q x k t : ℕ) : run q x (k+t) = run q (run q x k) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← add_assoc,run,ih,run]

theorem chunk (q x k y t z : ℕ) (hk : run q x k = y) (ht : run q y t ≠ z) :
    run q x (k+t) ≠ z := by
  rw [append, hk]
  exact ht

/-- All listed exponents give composite quotients. -/
def Eliminated (a b : ℕ) (ds : List ℕ) : Prop :=
  ∀ d ∈ ds, ¬ Nat.Prime ((a*10^d+1)/b)

theorem done_list (a b : ℕ) : Eliminated a b [] := by
  intro d hd
  contradiction

theorem add_case {a b d : ℕ} {ds : List ℕ} (hd : ¬Nat.Prime ((a*10^d+1)/b))
    (ht : Eliminated a b ds) : Eliminated a b (d::ds) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | h
  · exact hd
  · exact ht _ h

/-- A verified divisor or membership in the list checked by Fermat. -/
def covered (a b : ℕ) (ds : List ℕ) (d f : ℕ) : Bool :=
  let q := (a*10^d+1)/b
  decide (d ∈ ds ∨ (1 < f ∧ f < q ∧ q % f = 0))

theorem covered_sound {a b d f : ℕ} {ds : List ℕ}
    (hc : covered a b ds d f = true) (he : Eliminated a b ds) :
    ¬Nat.Prime ((a*10^d+1)/b) := by
  simp only [covered,decide_eq_true_eq] at hc
  rcases hc with hh | ⟨h₁,h₂,h₃⟩
  · exact he _ hh
  · intro hp
    have := hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h₃)
    omega

open Lean Elab Tactic

private def useLemma (lemmaName : Name) (args : Array Nat) : TacticM Unit := do
  let term := mkAppN (mkConst lemmaName) (args.map mkRawNatLit)
  let goal ← getMainGoal
  replaceMainGoal (← goal.apply term)

elab "decimalWitness" a:num b:num d:num : tactic => do
  let a := a.getNat
  let b := b.getNat
  let d := d.getNat
  let q := (a*10^d+1)/b
  useLemma ``excludes #[a,b,d,q]
  evalTactic (← `(tactic| decide +kernel))
  let z := 2^(b-1)%q
  let mut x := 2^a%q
  let mut t := d
  let size := max 1 (min 1000 (10000000/d))
  for _ in [:d/size] do
    if t ≤ size then break
    let mut y := x
    for _ in [:size] do
      y := tenth q y
    t := t-size
    useLemma ``chunk #[q,x,size,y,t,z]
    evalTactic (← `(tactic| decide +kernel))
    x := y
  evalTactic (← `(tactic| decide +kernel))

end DecimalFixedPoint.DecimalFermat
