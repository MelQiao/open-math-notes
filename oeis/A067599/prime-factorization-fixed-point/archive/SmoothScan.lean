import TriScan

/-! # A two-sided search for fixed points with bounded prime factors

The forward search stops when the accumulated ratio crosses a chosen
threshold. If the suffix place value exceeds the product so far, the
backward search uses the reciprocal bound on the suffix ratio instead.
The thresholds affect the running time but need not be optimal.
-/

namespace DecimalFixedPoint.Smooth

open Tri

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " /ₙ " => Nat.div

structure Entry where
  p : Nat
  num : Nat
  den : Nat
  deriving Repr

def table : List Entry :=
  [⟨2,1,0⟩,⟨3,1,0⟩,⟨5,1,0⟩,⟨7,10^13,1⟩,⟨11,10^9,1⟩,
   ⟨13,10^4,1⟩,⟨17,1,1⟩,⟨19,1,10^4⟩,⟨23,1,10^7⟩,⟨29,1,10^10⟩,
   ⟨31,1,10^13⟩,⟨37,1,10^16⟩,⟨41,1,10^18⟩,⟨43,1,10^20⟩,⟨47,1,10^22⟩]

structure Data where
  v : Nat
  c : Nat
  s : Nat
  deriving Repr

def blank : Data := ⟨1,0,1⟩

def join (x y : Data) : Data :=
  ⟨x.v *ₙ y.v, x.c *ₙ y.s +ₙ y.c, x.s *ₙ y.s⟩

def widthOf (p : Nat) := bif Nat.ble p 9 then 10 else 100

def radix (e : Nat) := bif Nat.ble e 9 then 10 else bif Nat.ble e 99 then 100 else 1000

def stamp (p e : Nat) : Data :=
  ⟨Nat.pow p e, p *ₙ radix e +ₙ e, widthOf p *ₙ radix e⟩

def strip (p : Nat) : Nat → Nat → Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → Nat × Nat) (fun n => (n,0)) fun _ recd n =>
    bif Nat.beq (n %ₙ p) 0 then
      let r := recd (n /ₙ p)
      (r.1,r.2 +ₙ 1)
    else (n,0)

def decode : List Entry → Nat → Nat
  | [], _ => 0
  | g::gs, n =>
    let (r,e) := strip g.p 131 n
    bif Nat.beq e 0 then decode gs r
    else
      let rest := decode gs r
      (g.p *ₙ radix e +ₙ e) *ₙ place gs r +ₙ rest
where
  place : List Entry → Nat → Nat
    | [], _ => 1
    | g::gs, n =>
      let (r,e) := strip g.p 131 n
      bif Nat.beq e 0 then place gs r
      else widthOf g.p *ₙ radix e *ₙ place gs r

def kernel (gs : List Entry) := Nat.pow (gs.map Entry.p).prod 131

def zeros : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun n => n) fun _ recd n =>
    bif Nat.beq (n %ₙ 10) 0 then recd (n /ₙ 10) else n

def powTen (m : Nat) :=
  let x := Nat.pow 10 (m.log2 *ₙ 1233 /ₙ 4096)
  bif Nat.ble (10 *ₙ x) m then 10 *ₙ x else x

def smooth (m : Nat) := Nat.beq (kernel table %ₙ m) 0

/-- A short suffix is recovered by a single division after zero padding. -/
def short (x : Data) : Bool :=
  let u := powTen x.v
  let y := zeros 80 ((x.c *ₙ u) /ₙ x.v +ₙ 1)
  !(Nat.beq x.v x.c) && Nat.ble u x.v && !(Nat.ble (10 *ₙ u) x.v) &&
    (!(smooth y) ||
      !(Nat.beq (x.v *ₙ y) (x.c *ₙ decode.place table y +ₙ decode table y)))

def stepInv (m w a : Nat) :=
  (a *ₙ ((w +ₙ 2) -ₙ ((a *ₙ m) %ₙ w))) %ₙ w

def inverse (m w : Nat) := Nat.rec (motive := fun _ => Nat)
  ((m *ₙ m *ₙ m) %ₙ w) (fun _ a => stepInv m w a) 7

/-- A long suffix gives the prefix product by modular inversion.
The product check guards the inverse, independently of how it was found. -/
def long (y : Data) : Bool :=
  let a := inverse y.v y.s
  let m := (y.c *ₙ a) %ₙ y.s
  Nat.beq y.s 1 ||
    (Nat.beq ((a *ₙ y.v) %ₙ y.s) 1 &&
      (Nat.beq m 0 || !(smooth m) ||
      !(Nat.beq (m *ₙ y.v) (decode table m *ₙ y.s +ₙ y.c))))

def low (gs : List Entry) := (gs.map Entry.p).prod
def high (gs : List Entry) := (gs.map fun g => 10 * widthOf g.p).prod

abbrev Visit := Data → Jobs

def batch (visit : Visit) (p c s l h : Nat) : Nat → Nat → Nat → Jobs :=
  Nat.rec (motive := fun _ => Nat → Nat → Jobs) (fun _ _ => .single true 1)
    fun _ recd e u =>
      bif Nat.ble h (u *ₙ l) then .single true 1
      else .pair (visit ⟨u,c +ₙ e,s⟩) (recd (e +ₙ 1) (u *ₙ p))

def choices (next : Visit) (a b : Nat) (g : Entry) (gs : List Entry) (x : Data) : Jobs :=
  let l := a *ₙ low gs
  let h := b *ₙ high gs
  let c := x.c *ₙ widthOf g.p +ₙ g.p
  let s := x.s *ₙ widthOf g.p
  .pair (next x)
    (.pair (batch next g.p (c *ₙ 10) (s *ₙ 10) l (h *ₙ s *ₙ 10)
          9 1 (x.v *ₙ g.p))
      (.pair (batch next g.p (c *ₙ 100) (s *ₙ 100) l (h *ₙ s *ₙ 100)
          90 10 (x.v *ₙ Nat.pow g.p 10))
        (batch next g.p (c *ₙ 1000) (s *ₙ 1000) l (h *ₙ s *ₙ 1000)
          32 100 (x.v *ₙ Nat.pow g.p 100))))

def stop (g : Entry) (x : Data) := Nat.ble (x.s *ₙ g.num) (x.v *ₙ g.den)

def walk (front : Bool) (a b : Nat) : List Entry → Visit
  | [], x =>
    bif front then .single (!(Nat.beq x.v x.c)) 1 else .single (long x) 8
  | g::gs, x =>
    bif Nat.ble (x.s *ₙ b *ₙ high (g::gs)) (x.v *ₙ a *ₙ low (g::gs)) then .single true 1
    else bif front && stop g x then .single (short x) 6
    else choices (walk front a b gs) a b g gs x

def tails : List Entry → Jobs
  | [] => .single true 1
  | g::gs => .pair (walk false g.num g.den (g::gs) blank) (tails gs)

def search := Jobs.pair (walk true 1 1 table blank) (tails table)

end DecimalFixedPoint.Smooth
