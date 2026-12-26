import Crossing
import UniformLast

/-! # Invariants after reading a prefix of a bounded fixed point -/

namespace DecimalFixedPoint.Uniform

open DecimalFixedPoint.Odd Tail

structure State (n N m a w : ℕ) (l : List ℕ) : Prop where
  size : N ≤ 10^16
  pos : 0 < m
  ordered : l.Pairwise (· < ·)
  factors : ∀ p ∈ l, p.Prime ∧ 1 ≤ n.factorization p
  bound : m*value n l < N
  low : space n l ≤ w
  high : w ≤ N
  fixed : m*value n l = fill n l a

structure Room (N m a w p P : ℕ) : Prop where
  square : m*p*p < N
  width : 100*P*P ≤ w
  cube : m ≤ 100*a+100 → m*p*p*p < N

variable {n N m a w p P q u v : ℕ} {l : List ℕ}

theorem Room.stop_false (h : Room N m a w p P) : stop N m a w p P = false := by
  apply Bool.eq_false_iff.mpr
  simp only [stop,ne_eq,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.mul_eq,Nat.add_eq]
  obtain ⟨h₁,h₂,h₃⟩ := h
  omega

theorem Room.weaken (h : Room N m a w p P) (hl : u ≤ p) (he : v ≤ P) :
    Room N m a w u v := by
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_left m hl) hl
  exact ⟨hh.trans_lt h.square,
    (Nat.mul_le_mul (Nat.mul_le_mul_left 100 he) he).trans h.width,
    fun ht => (Nat.mul_le_mul hh hl).trans_lt (h.cube ht)⟩

theorem Room.small (h : Room N m a w p (shift p)) (hw : w ≤ 10^16) :
    p < 10000000 := by
  have hh := h.width.trans hw
  by_contra! hl
  have hz : 10000001 ≤ shift p := hl.trans_lt (lt_shift p)
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 100 hz) hz
  omega

private theorem value_pos (hf : ∀ p ∈ l, p.Prime ∧ 1 ≤ n.factorization p) :
    0 < value n l := by
  induction l with
  | nil => exact Nat.one_pos
  | cons p l ih =>
    simp only [List.forall_mem_cons] at hf
    exact Nat.mul_pos (pow_pos hf.1.1.pos _) (ih hf.2)

theorem State.head (h : State n N m a w (p::l)) : p.Prime ∧ 1 ≤ n.factorization p :=
  h.factors p (List.mem_cons_self ..)

theorem State.upper (h : State n N m a w (p::l)) : p < 10^16 ∧ n.factorization p ≤ 60 := by
  have ht : p^n.factorization p < 10^16 :=
    lt_of_le_of_lt ((Nat.le_mul_of_pos_right _ (value_pos (n := n) (l := l)
      (fun r hr => h.factors r (List.mem_cons_of_mem _ hr)))).trans
      (Nat.le_mul_of_pos_left _ h.pos)) (h.bound.trans_le h.size)
  exact ⟨(Nat.le_self_pow (by have := h.head.2;omega) p).trans_lt ht,by
    by_contra! hh
    have := (Nat.pow_le_pow_right (by decide : 0<2) hh).trans
      (Nat.pow_le_pow_left h.head.1.two_le _)
    omega⟩

theorem State.peel (h : State n N m a w (p::l)) :
    State n N (m*p^n.factorization p)
      ((a*shift p+p)*shift (n.factorization p)+n.factorization p)
      (w/(shift p*shift (n.factorization p))) l := by
  have h₁ := h.bound
  have h₂ := h.fixed
  simp only [value,List.map_cons,List.prod_cons,← mul_assoc] at h₁ h₂
  exact ⟨h.size,Nat.mul_pos h.pos (pow_pos h.head.1.pos _),
    (List.pairwise_cons.mp h.ordered).2,
    fun r hr => h.factors r (List.mem_cons_of_mem _ hr),h₁,
    (Nat.le_div_iff_mul_le (width_pos n p)).mpr (by rw [mul_comm];exact h.low),
    (Nat.div_le_self _ _).trans h.high,h₂⟩

theorem State.climb (h : State n N m a w (p::l)) (hu : u ≤ p) :
    m*u < N ∧ shift u*10 ≤ w := by
  have ht := h.peel
  have hv := Nat.le_mul_of_pos_right (m*p^n.factorization p) (value_pos ht.factors)
  have hs : shift u ≤ shift p := Nat.pow_le_pow_right (by decide) (shift_mono hu)
  have he := ten_le h.head.2
  exact ⟨(Nat.mul_le_mul_left m (hu.trans (Nat.le_self_pow
    (by have := h.head.2;omega) p))).trans_lt (hv.trans_lt ht.bound),
    ((Nat.mul_le_mul hs he).trans (Nat.le_mul_of_pos_right _ (space_pos n l))).trans h.low⟩

theorem State.finish (h : State n N m a w [q]) (hp : 2 ≤ p) (ht : p < q) :
    last m a w p (shift p) = false := by
  have hw := h.low
  have he := h.fixed
  simp only [space,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hw
  simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at he
  exact last_false hp ht h.head.1 h.upper.1 h.head.2 h.upper.2 hw he

theorem State.lead_lt (h : State n N m a w (p::q::l)) : p < q :=
  (List.pairwise_cons.mp h.ordered).1 q (List.mem_cons_self ..)

theorem State.e_width (h : State n N m a w (p::q::l)) :
    m*p^n.factorization p*p < N ∧
    10*shift p ≤ w/(shift p*shift (n.factorization p)) := by
  rw [mul_comm 10]
  exact h.peel.climb h.lead_lt.le

theorem State.room (h : State n N m a w (p::q::l)) : Room N m a w p (shift p) := by
  have hp := h.head
  have he := hp.2
  have hp' := Nat.le_self_pow (by omega : n.factorization p ≠ 0) p
  have hb := h.e_width
  have hq := h.peel.head
  have ht := h.lead_lt
  have hu := Nat.le_div_iff_mul_le (width_pos n p) |>.mp hb.2
  refine ⟨(Nat.mul_le_mul_right p (Nat.mul_le_mul_left m hp')).trans_lt hb.1,?_,?_⟩
  · calc
      100*shift p*shift p = (10*shift p)*(shift p*10) := by ring
      _ ≤ 10*shift p*width n p := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (ten_le he))
      _ ≤ _ := hu
  intro hsmall
  have ht' := ht.le.trans (Nat.le_self_pow (by have := hq.2;omega : n.factorization q ≠ 0) q)
  have hu' := Nat.mul_le_mul (Nat.mul_le_mul_left m hp') ht'
  cases l with
  | cons r l =>
    exact (Nat.mul_le_mul_right p hu').trans_lt
      (h.peel.peel.climb (ht.trans h.peel.lead_lt).le).1
  | nil =>
    rcases he.eq_or_lt with he' | he'
    · rcases hq.2.eq_or_lt with hf | hf
      · have hz := h.peel.fixed
        change m*p^n.factorization p*(q^n.factorization q*1) =
          (((a*shift p+p)*shift (n.factorization p)+n.factorization p)*shift q+q)*
            shift (n.factorization q)+n.factorization q at hz
        rw [← he',← hf,pow_one,pow_one,mul_one,shift_digit (by decide : 0<1) (by decide)] at hz
        have hv := (bound_single hq.1 hz).1
        have h₁ := Nat.mul_le_mul_right p hsmall
        have h₂ := Nat.mul_le_mul_left a (lt_shift p).le
        rw [add_mul,mul_assoc] at h₁
        omega
      · have h₁ : p*p ≤ q^n.factorization q := by
          rw [← pow_two]
          exact (Nat.pow_le_pow_left ht.le 2).trans (Nat.pow_le_pow_right hq.1.pos hf)
        rw [mul_assoc (m*p)]
        exact (Nat.mul_le_mul (Nat.mul_le_mul_left m hp') h₁).trans_lt
          (by simpa only [value,List.map_singleton,List.prod_singleton] using h.peel.bound)
    · have h₁ : p*p ≤ p^n.factorization p := by
        rw [← pow_two]
        exact Nat.pow_le_pow_right hp.1.pos he'
      rw [mul_assoc m]
      exact (Nat.mul_le_mul_right p (Nat.mul_le_mul_left m h₁)).trans_lt hb.1

end DecimalFixedPoint.Uniform
