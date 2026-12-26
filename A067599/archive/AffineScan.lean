import FourLift

/-!
# Arithmetic tests for an affine middle prime

P*x = H*y + (-1)^d Q*z, with x,y,z pairwise coprime and supported
on 2 and 5. Only two geometric progression tests may be unbounded.
Reaching the end of an allotted depth without a proof returns false.
-/

namespace DecimalFixedPoint.Affine

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " /ₙ " => Nat.div

/-- Exclude u = v * 10^i for all i. -/
def apart (v : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) fun _ loop u =>
    (!Nat.beq u v) && (Nat.ble u v || !Nat.beq (u %ₙ 10) 0 || loop (u /ₙ 10))

def unequal (positive : Bool) (X H Y : ℕ) : Bool :=
  bif positive then !Nat.beq X (H +ₙ Y) else !Nat.beq (X +ₙ Y) H

def geometric (L B H : ℕ) (positive : Bool) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false) fun _ loop X Y =>
    let stop := bif positive then
        (bif Nat.ble L B then Nat.ble X Y else Nat.ble (H +ₙ Y) X)
      else Nat.ble H (X +ₙ Y)
    unequal positive X H Y && (stop || loop (L *ₙ X) (B *ₙ Y))

/-- Test the two cases in which y and exactly one of x,z exceed one. -/
def mixed (P H Q l m C d : ℕ) (positive : Bool) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true) fun _ loop j =>
    let r := (d +ₙ 1) *ₙ j
    let T := d *ₙ C
    bif Nat.ble T r then true else
      let Y := H *ₙ Nat.pow m j
      unequal positive P Y (Q *ₙ Nat.pow l (T -ₙ r)) &&
        (!Nat.beq (j %ₙ d) 0 ||
          unequal positive (P *ₙ Nat.pow l (C -ₙ (r /ₙ d))) Y Q) && loop (j +ₙ 1)

def onlyY (P H Q m C d : ℕ) (positive : Bool) : Bool :=
  (!Nat.beq (C %ₙ (d +ₙ 1)) 0) ||
    apart (H *ₙ Nat.pow m (d *ₙ (C /ₙ (d +ₙ 1)))) 512
      (bif positive then P -ₙ Q else P +ₙ Q)

def fixed (P H Q l m C d : ℕ) : Bool :=
  let s := Nat.beq (d %ₙ 2) 0
  let e := Nat.pow l C
  let g := Nat.pow l d
  let h := Nat.pow m d
  let f := Nat.pow l (d *ₙ C)
  apart (P *ₙ e) 512 (bif s then H +ₙ Q else H -ₙ Q) &&
    onlyY P H Q m C d s &&
    apart (Q *ₙ f) 512 (bif s then P -ₙ H else H -ₙ P) &&
    mixed P H Q l m C d s C 1 &&
    geometric l h H s 512 (P *ₙ e) Q &&
    geometric m g H s 512 P (Q *ₙ f)

def modulus : ℕ := 2328255930

def every (test : ℕ → Bool) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true fun j prev => test (j +ₙ 1) && prev

/-- Use only positive exponents, including for bases not invertible modulo modulus. -/
def cycle (M J K : ℕ) : Bool :=
  let g := M *ₙ J
  let H := M +ₙ 100
  Nat.beq (Nat.pow g 121 %ₙ modulus) (g %ₙ modulus) &&
    every (fun i =>
      let t := (K +ₙ M *ₙ Nat.pow g (2 *ₙ i -ₙ 1)) %ₙ modulus
      every (fun j => !Nat.beq t ((H *ₙ Nat.pow 10 j) %ₙ modulus)) 120) 60

def splitCase (p u M l m C J K : ℕ) : Bool :=
  let H := M +ₙ 100
  let G := M *ₙ J
  fixed K H (M *ₙ G) l m C 1 && fixed K H (M *ₙ G *ₙ G) l m C 2 &&
    (bif Nat.beq C 0 then cycle M J K else
      every (fun d => Nat.ble d 2 || !Nat.beq (C %ₙ (d +ₙ 1)) 0 ||
        onlyY K H (M *ₙ Nat.pow G d) m C d (Nat.beq (d %ₙ 2) 0)) C) &&
    every (fun d => !Nat.beq (u %ₙ d) 0 ||
      fixed (M *ₙ Nat.pow p (u /ₙ d) *ₙ K) H (Nat.pow J d) l m C d) u

def testBoth (p u M l m C B j : ℕ) : Bool :=
  bif Nat.beq (B %ₙ j) 0 then
    let k := B /ₙ j
    splitCase p u M l m C j k && splitCase p u M l m C k j
  else true

def divisors (p u M l m C B : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (testBoth p u M l m C B)
    fun k loop j =>
      bif Nat.ble (B +ₙ 1) (j *ₙ j) then true else
        loop j && loop (j +ₙ Nat.pow 2 k)

def stripped (p u M i j B : ℕ) : Bool :=
  Nat.ble B 1048576 && bif Nat.ble j i then divisors p u M 2 5 (i -ₙ j) B 10 1
    else divisors p u M 5 2 (j -ₙ i) B 10 1

def remove (b : ℕ) (next : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false) fun _ loop i A =>
    bif Nat.beq (A %ₙ b) 0 then loop (i +ₙ 1) (A /ₙ b) else next i A

def initial (p u M A : ℕ) : Bool :=
  remove 2 (fun i T => remove 5 (stripped p u M i) 32 0 T) 32 0 A

def powers (p : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true) fun _ loop u M =>
    bif Nat.ble 10000000000 M then true else
      let A := p *ₙ Uniform.pad u +ₙ u
      (Nat.ble M (100 *ₙ A +ₙ 100) || Nat.ble (10000 *ₙ A +ₙ 1111) M ||
        initial p u M A) && loop (u +ₙ 1) (M *ₙ p)

def base (p : ℕ) : Bool :=
  bif Four.candidate p && (!Nat.beq p 5) then powers p 98 2 (p *ₙ p) else true

def jobs := Four.ranges base 100000 1 15 3

end DecimalFixedPoint.Affine
