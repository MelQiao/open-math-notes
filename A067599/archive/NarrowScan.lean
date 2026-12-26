import UniformScan

/-! # Filter a whole subtree by the interval containing every possible padded number -/

namespace DecimalFixedPoint.Narrow

open Uniform
open Tri (Jobs)

local infixl:65 " +ₙ " => Nat.add
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " /ₙ " => Nat.div

/-- No multiple of m lies strictly between a*w and (a+1)*w. -/
def empty (m a w : ℕ) : Bool :=
  Nat.ble (w +ₙ (a *ₙ w %ₙ m)) m

def possible (p : ℕ) : Bool :=
  bif Nat.ble p 47 then Nat.beq (Nat.land (Nat.shiftRight 151872736995500 p) 1) 1
  else Nat.beq (Nat.gcd p 614889782588491410) 1

def powers (N : ℕ) (next : Search) (a w p P : ℕ) : ℕ → ℕ → ℕ → Jobs :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Jobs) (fun _ _ => .single true 1) fun _ loop e t =>
    let E := pad e
    let w' := w /ₙ (P *ₙ E)
    bif Nat.ble N (t *ₙ p) || Nat.ble (w' +ₙ 1) (10 *ₙ P) then .single true 1
    else
      let c := a *ₙ E +ₙ e
      let here := bif empty t c w' then Jobs.single true 2 else expand N next t c w' p P
      .pair here (loop (e +ₙ 1) (t *ₙ p))

def trial (N : ℕ) (next : Search) (m a w p : ℕ) : Jobs :=
  bif possible p then
    let P := scale p
    powers N next (a *ₙ P +ₙ p) w p P 60 1 (m *ₙ p)
  else .single true 1

def sweep (N : ℕ) (next : Search) (m a w : ℕ) : ℕ → ℕ → Jobs :=
  Nat.rec (motive := fun _ => ℕ → Jobs) (trial N next m a w) fun k loop p =>
    bif stop N m a w p (scale p) then .single true 1 else
      .pair (loop p) (loop (p +ₙ Nat.pow 2 (k+1)))

def tree (N : ℕ) : ℕ → Search :=
  Nat.rec (motive := fun _ => Search) (fun _ _ _ _ => .single false 0)
    fun _ loop m a w p => sweep N loop m a w 23 p

def all (N : ℕ) : Jobs :=
  .pair (trial N (tree N 8) 1 0 N 2) (tree N 9 1 0 N 3)

end DecimalFixedPoint.Narrow
