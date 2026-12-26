import BatchRecovery
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Choose

/-!
# Choosing possibly overlapping divisors of a progression

At each step only a short list of indices is lost. The bound on the
number of divisors is used for positive integers up to C^h for the initial step.
-/

namespace DecimalFixedPoint.Batch

/-- Every allowed index carries a large divisor. No primality is assumed. -/
structure Window (s : Finset ℕ) (d : ℕ → ℕ) (x R I b C : ℕ) : Prop where
  index : ∀ i ∈ s, i < I
  low : ∀ i ∈ s, b ≤ d i
  high : ∀ i ∈ s, d i ≤ C
  unit : ∀ i ∈ s, (d i).Coprime R
  term : ∀ i ∈ s, d i ∣ x + R*i

variable {s : Finset ℕ} {d : ℕ → ℕ} {x R I b C G P N h : ℕ}

def available (s : Finset ℕ) (d : ℕ → ℕ) (G P : ℕ) : Finset ℕ :=
  s.filter (fun i => P.gcd (d i) ≤ G)

def loss (I G N : ℕ) := N * (I / (G+1) + 1)

theorem Window.room (hw : Window s d x R I b C) (hp : 0 < P) (hn : P.divisors.card ≤ N) :
    s.card - loss I G N ≤ (available s d G P).card := by
  let bad := s.filter (fun i => ¬ P.gcd (d i) ≤ G)
  let tag (i : ℕ) := (P.gcd (d i), i / (G+1))
  have hb : bad.card ≤ (P.divisors ×ˢ Finset.range (I / (G+1) + 1)).card := by
    apply Finset.card_le_card_of_injOn tag
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).1
      exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hp.ne'⟩,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hw.index i hi').le))⟩
    · intro i hi j hj he
      obtain ⟨hi',hl⟩ := Finset.mem_filter.mp hi
      have hj' := (Finset.mem_filter.mp hj).1
      have he₁ : P.gcd (d i) = P.gcd (d j) := congrArg Prod.fst he
      have he₂ : i / (G+1) = j / (G+1) := congrArg Prod.snd he
      have h₁ := Nat.dvd_trans (Nat.gcd_dvd_right P (d i)) (hw.term i hi')
      have h₂ := Nat.dvd_trans (Nat.gcd_dvd_right P (d j)) (hw.term j hj')
      rw [← he₁] at h₂
      have hc := Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right P (d i)) (hw.unit i hi')
      have hem : i ≡ j [MOD P.gcd (d i)] :=
        Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel
          (Nat.ModEq.refl x) ((Nat.modEq_zero_iff_dvd.mpr h₁).trans
            (Nat.modEq_zero_iff_dvd.mpr h₂).symm))
      have hg : G+1 ≤ P.gcd (d i) := Nat.lt_of_not_ge hl
      rcases le_total i j with h|h
      · exact short_block (Nat.succ_pos G) hg he₂ hem h
      · exact (short_block (Nat.succ_pos G) hg he₂.symm hem.symm h).symm
  rw [Finset.card_product, Finset.card_range] at hb
  have bl : bad.card ≤ loss I G N := hb.trans (Nat.mul_le_mul_right _ hn)
  have he : (available s d G P).card + bad.card = s.card :=
    Finset.card_filter_add_card_filter_not (fun i => P.gcd (d i) ≤ G)
  omega

/-- P is the current least common multiple. -/
def Walk (s : Finset ℕ) (d : ℕ → ℕ) (G : ℕ) :
    (h P : ℕ) → (Fin h → ℕ) → Prop
  | 0, _, _ => True
  | n+1, P, z =>
    z 0 ∈ available s d G P ∧ Walk s d G n (P.lcm (d (z 0))) (Fin.tail z)

private theorem select {a : Finset ℕ} {L : ℕ} (ha : L ≤ a.card) :
    ∃ z : Fin L → ℕ, Function.Injective z ∧ ∀ j, z j ∈ a := by
  have hb : L ≤ Fintype.card a := by simpa using ha
  let e (j : Fin L) := (Fintype.equivFin a).symm (Fin.castLE hb j)
  refine ⟨fun j => (e j).val, ?_, fun j => (e j).property⟩
  intro i j he
  have hij := (Fintype.equivFin a).symm.injective (show e i = e j from Subtype.ext he)
  exact Fin.ext (congrArg (@Fin.val (Fintype.card a)) hij)

theorem Window.walks (hw : Window s d x R I b C) (hb : 0 < b) (hc : 0 < C) (hp : 0 < P)
    (hn : ∀ z, 0 < z → z ≤ P * C^h → z.divisors.card ≤ N) :
    ∃ v : (Fin h → Fin (s.card - loss I G N)) → (Fin h → ℕ),
      Function.Injective v ∧ ∀ t, Walk s d G h P (v t) := by
  induction h generalizing P with
  | zero => exact ⟨fun _ _ => 0, fun _ _ _ => Subsingleton.elim _ _, fun _ => trivial⟩
  | succ n ih =>
    let L := s.card - loss I G N
    have ha := hw.room (G := G) hp (hn P hp
      (Nat.le_mul_of_pos_right P (pow_pos hc _)))
    obtain ⟨k,hk,ak⟩ := select ha
    have hnext (j : Fin L) :
        ∃ v : (Fin n → Fin L) → (Fin n → ℕ), Function.Injective v ∧
          ∀ t, Walk s d G n (P.lcm (d (k j))) (v t) := by
      have hi := (Finset.mem_filter.mp (ak j)).1
      have hd := hb.trans_le (hw.low _ hi)
      have hu := Nat.le_of_dvd (Nat.mul_pos hp hd) (Nat.lcm_dvd_mul P (d (k j)))
      apply ih (Nat.lcm_pos hp hd)
      intro z hz hz'
      apply hn z hz
      exact hz'.trans ((Nat.mul_le_mul_right (C^n)
        (hu.trans (Nat.mul_le_mul_left P (hw.high _ hi)))).trans_eq
          (by rw [pow_succ', Nat.mul_assoc]))
    choose v hv av using hnext
    refine ⟨fun t => Fin.cons (α := fun _ => ℕ) (k (t 0)) (v (t 0) (Fin.tail t)), ?_, ?_⟩
    · intro a b he
      have h₀ := hk (show k (a 0) = k (b 0) by simpa using congrFun he 0)
      have h₁ : v (a 0) (Fin.tail a) = v (b 0) (Fin.tail b) := by
        funext j
        simpa using congrFun he j.succ
      rw [h₀] at h₁
      have h₂ := hv _ h₁
      exact funext (Fin.cases h₀ (fun j => congrFun h₂ j))
    · intro t
      simp only [Walk, Fin.cons_zero, Fin.tail_cons]
      exact ⟨ak _,av _ _⟩

end DecimalFixedPoint.Batch
