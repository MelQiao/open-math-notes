/-!
# The numerical part of the even powerful search

All trial values (including the Newton estimates) are guarded by exact
integer inequalities. The soundness proof uses none of the estimates.
-/

namespace DecimalFixedPoint.Even

structure Gate where
  p : Nat
  width : Nat
  table : Nat

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " /ₙ " => Nat.div
def hi (a b : Nat) := bif Nat.ble a b then b else a
def lo (a b : Nat) := bif Nat.ble a b then a else b

def cost (r k : Nat) := Nat.land (Nat.shiftRight r (34 *ₙ lo 80 k)) 17179869183

def price (g : Gate) (k : Nat) := cost g.table k

def step (n x : Nat) := (x +ₙ n /ₙ x) /ₙ 2

/-- Estimate the floor of the square root. -/
def guess (n : Nat) : Nat :=
  let x := Nat.shiftLeft 1 (n.log2 /ₙ 2 +ₙ 1)
  let x := step n x
  let x := step n x
  let x := step n x
  let x := step n x
  let x := step n x
  let x := step n x
  let x := step n x
  let x := step n x
  let x := step n x
  lo x (step n x)

def order (m : Nat) : Nat :=
  let j := m.log2 *ₙ 1233 /ₙ 4096
  bif Nat.ble (Nat.pow 10 (j +ₙ 1)) m then j +ₙ 1 else j

/-- A suffix product is odd and m times that product ends in 2.
Scale it up by powers of ten to cover shorter suffix lengths. -/
def unpad (m fail : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) fun t recd y =>
    bif Nat.beq (y %ₙ 10) 0 then recd (y /ₙ 10)
    else bif Nat.beq (y %ₙ 2) 1 && Nat.beq (m *ₙ y %ₙ 10) 2 then t +ₙ 1 else fail

def lift (b : Bool) (v : Nat) := bif b then v *ₙ v else v

/-- Return a necessary lower bound on suffix length.
For squares this applies to lengths congruent to t modulo 2. -/
def limit (b : Bool) (a m t : Nat) : Nat :=
  let u := Nat.pow 10 t
  let x := a *ₙ u
  let w := x /ₙ m
  let z := bif b then guess w else w
  bif Nat.ble (x +ₙ 1) (m *ₙ lift b z) then 0
  else bif Nat.ble (m *ₙ lift b (z +ₙ 2) +ₙ 1) (x +ₙ u) then 0
  else
    let y := lift b (z +ₙ 1)
    bif Nat.ble (m *ₙ y +ₙ 1) (x +ₙ u) then unpad m (t +ₙ 1) t y else t +ₙ 1

def squareLimit (a m : Nat) : Nat :=
  let t := order (a *ₙ m)
  let r := limit true a m (t -ₙ 1)
  lo (limit true a m t) (bif Nat.ble (r +ₙ 1) t then r else t +ₙ 1)

def noSquare (m : Nat) : Bool := !(Nat.beq (m %ₙ 5) 2 || Nat.beq (m %ₙ 5) 3)

def tall (g : Gate) (a m k : Nat) : Bool :=
  Nat.ble ((a +ₙ 1) *ₙ 10000) (m *ₙ g.p *ₙ price g k)

def tight (g : Gate) (a m s : Nat) : Bool :=
  Nat.ble ((a +ₙ 1) *ₙ 10000) (m *ₙ price g s)

def closed (g : Gate) (a m k s : Nat) : Bool := tall g a m k && tight g a m s

/-- Each fork represents an exhaustive disjunction. Keeping the tree
explicit lets the kernel check independent subtrees in bounded batches. -/
inductive Test where
  | ok
  | bad
  | both (left right : Test)

def Test.valid : Test → Bool
  | .ok => true
  | .bad => false
  | .both x y => x.valid && y.valid

theorem Test.split {x y : Test} (hx : x.valid = true) (hy : y.valid = true) :
    (Test.both x y).valid = true := by simp [Test.valid, hx, hy]

abbrev Check := Nat → Nat → Nat → Nat → Test

def run (g : Gate) (next : Check) (a m k s : Nat) : Test :=
  bif Nat.beq s 0 && Nat.beq a m then .bad
  else
    let k := hi k g.width
    let s := hi s g.width
    bif closed g a m k s then .ok
    else
      let k' := bif tall g a m k then k else hi k (limit false a m (order m))
      let s' := bif noSquare m then 80 else bif tight g a m s then s else hi s (squareLimit a m)
      next a m k' s'

def powers (next : Check) (p a k : Nat) : Nat → Nat → Nat → Test :=
  Nat.rec (motive := fun _ => Nat → Nat → Test) (fun _ _ => .ok) fun _ rest e m =>
    bif Nat.ble (a +ₙ 10) m then .ok
    else .both (next (a +ₙ e) m k k) (rest (e +ₙ 1) (m *ₙ p))

def choose (next : Check) (g : Gate) (a m k s : Nat) : Test :=
  let h := a *ₙ Nat.pow 10 g.width +ₙ 10 *ₙ g.p
  let v := m *ₙ g.p *ₙ g.p
  let l := k -ₙ g.width
  .both (next (h +ₙ 2) v l (s -ₙ g.width)) (powers next g.p h l 7 3 (v *ₙ g.p))

def walk (wall : Gate) : List Gate → Check
  | [] => fun a m k s => bif closed wall a m k s then .ok else .bad
  | g :: gs => fun a m k s =>
    bif closed g a m k s then .ok
    else
      let next := walk wall gs
      .both (next a m k s) (choose (run (gs.headD wall) next) g a m k s)

def branch (wall : Gate) (gs : List Gate) (a m : Nat) :=
  run (gs.headD wall) (walk wall gs) a m 0 0

structure Small where
  p : Nat
  place : Nat
  num : Nat
  den : Nat

def spaceFor (x : Small) (a m : Nat) : Bool :=
  !(Nat.ble ((a +ₙ 1) *ₙ x.num) (m *ₙ x.den))

def smallPowers (next : Nat → Nat → Test) (p h : Nat) (g : Small) :
    Nat → Nat → Nat → Test :=
  Nat.rec (motive := fun _ => Nat → Nat → Test) (fun _ _ => .ok) fun i rest e m =>
    bif spaceFor g (h +ₙ e +ₙ i) m then
      .both (next (h +ₙ e) m) (rest (e +ₙ 1) (m *ₙ p))
    else .ok

def bottom : Small := ⟨0,0,1,1⟩

def prefixes (last : Nat → Nat → Test) : List Small → Nat → Nat → Test
  | [], a, m => bif Nat.beq (m %ₙ 2) 0 then last a m else .ok
  | x :: xs, a, m =>
    bif spaceFor x a m then
      let h := a *ₙ x.place +ₙ x.p
      let next := prefixes last xs
      let g := xs.headD bottom
      .both (next a m) (.both (smallPowers next x.p (h *ₙ 10) g 8 2 (m *ₙ x.p *ₙ x.p))
        (smallPowers next x.p (h *ₙ 100) g 17 10 (m *ₙ Nat.pow x.p 10)))
    else .ok

end DecimalFixedPoint.Even
