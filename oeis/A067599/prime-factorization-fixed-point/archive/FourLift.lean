import UniformScan

/-!
# A067599 with four primes: recover two unknown blocks at once

With middle exponents both one, put R = shift r, S = shift s,
T = shift q * shift w, F = q^w, A = a(p^u), M = p^u. Then

  M*r*s*F = 10*T*Y + C,
  Y = (10*A*R+1)*S + 10*r*S + s,  C = T+q*shift w+w.

The right side fixes Y modulo F. An empty interval is checked at the base
of the recursion, so the proof does not depend on the estimate for its depth.
-/

namespace DecimalFixedPoint.Four

open Tri Uniform

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " /ₙ " => Nat.div

def wheel : ℕ :=
  62797802135946735863734268232365323600796854989079318289826397214991489160762431714712874321823048719463864215556568570809157897364620234601356930764612312239892910549558645813243759770009793795858849126367670

def candidate (p : ℕ) : Bool :=
  bif Nat.ble p 503 then Tri.primeTest p else Nat.beq (Nat.gcd p wheel) 1

def lifts (b S M F D C hi : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun y => Nat.ble hi y) fun _ loop y =>
    bif Nat.ble hi y then true else
    let r := (y -ₙ b) /ₙ (10 *ₙ S)
    let s := y %ₙ S
    ((!Nat.beq (M *ₙ F *ₙ r *ₙ s) (D *ₙ y +ₙ C)) || !candidate r || !candidate s) &&
      loop (y +ₙ F)

def band (M A q F D C x R S : ℕ) : Bool :=
  let b := (10 *ₙ A *ₙ R +ₙ 1) *ₙ S
  let l := b +ₙ R *ₙ S
  let hi := b +ₙ 10 *ₙ (bif Nat.ble R q then R else q) *ₙ S
  let delta := (F -ₙ ((x +ₙ l) %ₙ F)) %ₙ F
  lifts b S M F D C hi 128 (l +ₙ delta)

def two (M A q Q F D C x : ℕ) : Bool :=
  widths Q 1 (fun R => widths Q 1 (band M A q F D C x R) 16 R) 16 10

def even (q Q F D C x : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true) fun _ loop u M =>
    bif Nat.ble (30000000 *ₙ Q) (M *ₙ F) then true else
      let A := 2 *ₙ pad u +ₙ u
      (bif Nat.ble (100000 *ₙ (A +ₙ 1) *ₙ Q) (M *ₙ F) then true
       else bif Nat.beq ((C +ₙ M) %ₙ (Nat.gcd D (2 *ₙ M))) 0 then
           two M A q Q F D C x
       else true) && loop (u +ₙ 1) (2 *ₙ M)

/-- Only a hint. The inverse relation is checked explicitly. -/
def inverse (F D : ℕ) : ℕ :=
  let j := 10 -ₙ (Nat.pow (F %ₙ 10) 3 %ₙ 10)
  let a := (j *ₙ F +ₙ 1) /ₙ 10
  let e := bif Nat.ble D 1000 then 3 else bif Nat.ble D 10000 then 4
    else bif Nat.ble D 100000 then 5 else bif Nat.ble D 1000000 then 6
    else bif Nat.ble D 10000000 then 7 else bif Nat.ble D 100000000 then 8 else 9
  Nat.pow a e %ₙ F

def run (q : ℕ) : Bool :=
  bif candidate q then
    let Q := Uniform.scale q
    let F := q *ₙ q
    let D := 100 *ₙ Q
    let C := 10 *ₙ Q +ₙ 10 *ₙ q +ₙ 2
    let i := inverse F D
    Nat.beq (D *ₙ i %ₙ F) 1 &&
      even q Q F D C (C *ₙ i %ₙ F) 30 2 4
  else true

def sweep (test : ℕ → Bool) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) test fun k loop q =>
    loop q && loop (q +ₙ Nat.pow 2 (k+1))

def ranges (test : ℕ → Bool) (cap depth : ℕ) : ℕ → ℕ → Jobs :=
  Nat.rec (motive := fun _ => ℕ → Jobs) (fun q => .single (sweep test depth q) 1)
    fun k loop q =>
      bif Nat.ble cap q then .single true 1 else
        .pair (loop q) (loop (q +ₙ Nat.pow 2 (depth+k+1)))

def squareJobs := ranges run 2500000 8 13 7

end DecimalFixedPoint.Four
