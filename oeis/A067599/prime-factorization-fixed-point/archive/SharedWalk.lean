import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # One integer recurrence at the actual place value and modulo a decimal power -/

namespace DecimalFixedPoint.Shared

structure State where
  x : ℤ
  y : ℤ
  a : ℤ
  b : ℤ

def State.form (t : State) (L : ℤ) := t.a*L+t.b
def State.trace (t : State) (L R : ℤ) := (L^2+R)*t.x+t.form L

def walk (L R : ℤ) (t : State) : ℕ → State
  | 0 => t
  | i+1 =>
    let s := walk L R t i
    ⟨L*s.x-s.y+s.a,L*s.y-s.trace L R,s.b,-R*s.a⟩

variable {t : State} {L Q R W m c : ℤ} {i j : ℕ}

theorem trace_step (L R : ℤ) (t : State) (i : ℕ) :
    (walk L R t (i+1)).trace L R =
      L*(walk L R t i).trace L R-(L^2+R)*(walk L R t i).y := by
  rw [walk]
  dsimp [State.trace,State.form]
  ring

theorem y_step (L R : ℤ) (t : State) (i : ℕ) :
    (walk L R t (i+1)).y = L*(walk L R t i).y-(walk L R t i).trace L R := by
  rw [walk]

theorem form_pair (L R Q : ℤ) (t : State) (i : ℕ) :
    (walk L R t (i+2)).form Q = -R*(walk L R t i).form Q := by
  rw [walk,walk]
  dsimp [State.form]
  ring

theorem form_one (hW : Q^2+R=W^2) (L : ℤ) (t : State) :
    (walk L R t 1).form Q = Q*t.form Q-W^2*t.a := by
  rw [walk,walk,← hW]
  dsimp [State.form]
  ring

private theorem mode (hL : L ≡ Q [ZMOD m]) (hW : Q^2+R=W^2) (t : State) (i : ℕ) :
    (walk L R t i).trace L R + W*(walk L R t i).y ≡
      (Q-W)^i*(t.trace L R+W*t.y) [ZMOD m] := by
  induction i with
  | zero => rw [walk,pow_zero,one_mul]
  | succ i ih =>
    rw [trace_step,y_step,pow_succ' (Q-W) i,mul_assoc (Q-W)]
    refine Int.ModEq.trans ?_ (ih.mul_left (Q-W))
    have hD : L^2+R ≡ W^2 [ZMOD m] := hW ▸ (hL.pow 2).add_right R
    let s := walk L R t i
    refine Int.ModEq.trans (((hL.mul_right (s.trace L R)).sub
      (hD.mul_right s.y)).add (((hL.mul_right s.y).sub
        (Int.ModEq.refl (s.trace L R))).mul_left W)) ?_
    refine (show ∀ a b : ℤ, a = b → a ≡ b [ZMOD m] by rintro a _ rfl; rfl) _ _ ?_
    change _ = (Q-W)*(s.trace L R+W*s.y)
    ring

/-- Specializing the same trace at both ends of the recurrence gives a
congruence in the initial constants, with no unknown square root left. -/
theorem vanish_mod (hL : L ≡ Q [ZMOD m]) (hW : Q^2+R=W^2)
    (hx : t.x ≡ 0 [ZMOD m]) (hy : t.y^2 ≡ c [ZMOD m])
    (hj : (walk L R t j).x = 0) :
    (2*(walk L R t j).form Q-((Q+W)^j+(Q-W)^j)*t.form Q)^2 ≡
    ((Q-W)^j-(Q+W)^j)^2*W^2*c [ZMOD m] := by
  have ht : t.trace L R ≡ t.form Q [ZMOD m] := by
    simpa [State.trace,State.form] using
      (hx.mul_left (L^2+R)).add ((hL.mul_left t.a).add_right t.b)
  have hu : (walk L R t j).trace L R ≡ (walk L R t j).form Q [ZMOD m] := by
    unfold State.trace State.form
    rw [hj,mul_zero,zero_add]
    exact (hL.mul_left _).add_right _
  have ha := (mode hL hW t j).trans ((ht.add_right _).mul_left _)
  have hb := (mode hL (W:= -W) (by rw [neg_sq]; exact hW) t j).trans
    ((ht.add_right _).mul_left _)
  rw [sub_neg_eq_add] at hb
  have hv : 2*(walk L R t j).form Q-((Q+W)^j+(Q-W)^j)*t.form Q ≡
      ((Q-W)^j-(Q+W)^j)*W*t.y [ZMOD m] := by
    have hz := hu.symm.mul_left 2
    have hd := ha.add hb
    rw [show (walk L R t j).trace L R + W*(walk L R t j).y +
        ((walk L R t j).trace L R + -W*(walk L R t j).y) =
          2*(walk L R t j).trace L R by ring] at hd
    refine Int.ModEq.trans ((hz.trans hd).sub_right _) ?_
    refine (show ∀ a b : ℤ, a = b → a ≡ b [ZMOD m] by rintro a _ rfl; rfl) _ _ ?_
    ring
  have hs := hv.pow 2
  rw [mul_pow,mul_pow] at hs
  exact hs.trans (hy.mul_left _)

end DecimalFixedPoint.Shared
