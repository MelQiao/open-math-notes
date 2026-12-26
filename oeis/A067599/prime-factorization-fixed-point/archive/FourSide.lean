import FourLift

/-!
# Square at the end, with one earlier singleton

After fixing q, x^e and the exponent u on 2, only y is unknown.
For each decimal width of y the equation has the form P*y = K*y+B.
-/

namespace DecimalFixedPoint.Four

open Uniform

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " /ₙ " => Nat.div

def linear (P K L B Y : ℕ) : Bool :=
  let n := L *ₙ Y +ₙ B
  let d := P -ₙ K
  (!Nat.beq (n %ₙ d) 0) || (!possible (n /ₙ d)) || (!Nat.beq (scale (n /ₙ d)) Y)

def sides (A P x X e E q Q : ℕ) : Bool :=
  let D := 100 *ₙ Q
  let T := 10 *ₙ Q
  let C := 10 *ₙ q +ₙ 2
  let K := D *ₙ X *ₙ E
  let U := ((A *ₙ X +ₙ x) *ₙ E +ₙ e) *ₙ D
  let V := ((X +ₙ x) *ₙ E +ₙ e) *ₙ T +ₙ C
  widths Q 1 (linear P D U (T +ₙ C)) 16 X &&
    widths X 1 (linear P K (A *ₙ K) V) 16 10

def exps (A x X q Q : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true) fun _ loop e P =>
    let H := 1000 *ₙ (A +ₙ 1) *ₙ X *ₙ Q
    bif Nat.ble (H *ₙ 100) P then true else
      let E := pad e
      (Nat.ble (H *ₙ E) P || sides A P x X e E q Q) && loop (e +ₙ 1) (P *ₙ x)

def leading (x X q Q : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true) fun _ loop u P =>
    bif Nat.ble (3000000 *ₙ X *ₙ Q) P then true else
      let A := 2 *ₙ pad u +ₙ u
      (Nat.ble (10000 *ₙ (A +ₙ 1) *ₙ X *ₙ Q) P ||
        exps A x X q Q 30 2 P) && loop (u +ₙ 1) (P *ₙ 2)

def inside (q Q F x : ℕ) : Bool :=
  bif possible x then
    let X := scale x
    let N := x *ₙ x *ₙ F
    Nat.ble (60000 *ₙ X *ₙ Q) N || leading x X q Q 30 2 (4 *ₙ N)
  else true

def across (q Q F : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (inside q Q F) fun k loop x =>
    bif Nat.ble q x || Nat.ble (600000 *ₙ Q) (x *ₙ F) then true
    else loop x && loop (x +ₙ Nat.pow 2 (k+1))

def side (q : ℕ) : Bool :=
  bif candidate q then
    let Q := scale q
    let F := q *ₙ q
    Nat.ble (200000 *ₙ Q) F || across q Q F 11 3
  else true

def sideJobs : Tri.Jobs :=
  .pair (ranges side 10000 4 9 7)
    (.pair (ranges side 100000 6 10 10001) (ranges side 2500000 9 12 100001))

end DecimalFixedPoint.Four
