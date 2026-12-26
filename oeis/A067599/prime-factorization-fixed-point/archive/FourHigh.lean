import FourLift

/-!
# Lifting through the final prime power

For w ≥ 3 and q ≥ 101, all exponents have a single digit. Recover
the earlier three blocks B = Z*y+V from D*y+C ≡ 0 mod F where F=q^w.
Here Z=1, V=0, or Z=10, V=1 when the third exponent must be one.
We check the inverse and the end of the lifting interval in the kernel.
-/

namespace DecimalFixedPoint.Four

open Tri Uniform

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " /ₙ " => Nat.div

def firstPair (M b s z R : ℕ) : Bool :=
  let v := b %ₙ 10
  let r := b /ₙ 10 %ₙ R
  let a := b /ₙ 10 /ₙ R
  let u := a %ₙ 10
  let p := a /ₙ 10
  !Nat.beq (Nat.pow p u *ₙ Nat.pow r v *ₙ Nat.pow s z) M ||
    !candidate p || !candidate r || !candidate s

def third (M b z S : ℕ) : Bool :=
  let s := b %ₙ S
  bif Nat.ble 5 s && Nat.beq (M %ₙ s) 0 then
    widths S 1 (firstPair M (b /ₙ S) s z) 16 10
  else true

def decode (Q M B : ℕ) : Bool :=
  widths Q 1 (third M (B /ₙ 10) (B %ₙ 10)) 16 10

def stride (Q Z V F D C hi : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true) fun _ loop y =>
    bif Nat.ble hi y then true else
      decode Q ((D *ₙ y +ₙ C) /ₙ F) (Z *ₙ y +ₙ V) && loop (y +ₙ F)

def chunk (Q Z V F D C hi : ℕ) : ℕ → ℕ → Jobs :=
  Nat.rec (motive := fun _ => ℕ → Jobs)
    (fun y => .single (stride Q Z V F D C hi 256 y) 1)
    fun k loop y =>
      bif Nat.ble hi y then .single true 0 else
        .pair (loop y) (loop (y +ₙ Nat.pow 2 (8+k) *ₙ F))

def recover (Q Z V F D C hi : ℕ) : Jobs :=
  let j := inverse F D
  let lo := (F -ₙ (C *ₙ j %ₙ F)) %ₙ F
  .pair (.single (Nat.beq (D *ₙ j %ₙ F) 1 && Nat.ble hi (lo +ₙ 131072 *ₙ F)) 1)
    (chunk Q Z V F D C hi 9 lo)

def power (q Q w : ℕ) : Jobs :=
  let F := Nat.pow q w
  bif Nat.ble F (20000000 *ₙ q) then
    bif Nat.ble 1000 q then
      recover Q 10 1 F (100 *ₙ Q) (10 *ₙ Q +ₙ 10 *ₙ q +ₙ w) (100 *ₙ q *ₙ Q *ₙ Q)
    else recover Q 1 0 F (10 *ₙ Q) (10 *ₙ q +ₙ w) (1000 *ₙ q *ₙ Q *ₙ Q)
  else .single true 0

def high (q : ℕ) : Jobs :=
  bif candidate q then .pair (power q (Uniform.scale q) 3) (power q (Uniform.scale q) 4) else .single true 0

def allHigh : ℕ → ℕ → Jobs :=
  Nat.rec (motive := fun _ => ℕ → Jobs) high fun k loop q =>
    bif Nat.ble 4473 q then .single true 0 else
      .pair (loop q) (loop (q +ₙ Nat.pow 2 (k+1)))

def highJobs := allHigh 12 101

end DecimalFixedPoint.Four
