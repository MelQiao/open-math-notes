import TriScan

/-!
# A length-limited search for arbitrary factorizations

The current prefix has product m, code a, and room w (the largest
remaining power of ten). Singletons at the end use division.
For a final exponent at least two, binary search uses the unique
crossing of m*q^b and z+e*q. All test outcomes are exact.
-/

namespace DecimalFixedPoint.Uniform

open Tri

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " /ₙ " => Nat.div

def scale (p : ℕ) : ℕ :=
  bif Nat.ble p 9 then 10 else bif Nat.ble p 99 then 100 else
  bif Nat.ble p 999 then 1000 else bif Nat.ble p 9999 then 10000 else
  bif Nat.ble p 99999 then 100000 else bif Nat.ble p 999999 then 1000000 else 10000000

def pad (e : ℕ) := bif Nat.ble e 9 then 10 else 100

/-- Small primes as bits. Above 31 just test coprimality to 31!. -/
def possible (p : ℕ) : Bool :=
  bif Nat.ble p 31 then Nat.beq (Nat.land (Nat.shiftRight 2693408940 p) 1) 1
  else Nat.beq (Nat.gcd p 8222838654177922817725562880000000) 1

def seek (m z b e : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false) fun _ loop l h =>
    bif Nat.ble h l then true else
      let u := (l +ₙ h) /ₙ 2
      let left := m *ₙ Nat.pow u b
      let right := z +ₙ e *ₙ u
      bif Nat.beq left right then Nat.ble 4 u && Nat.beq (u %ₙ 3) 0
      else bif Nat.ble left right then loop (u +ₙ 1) h
      else loop l u

def interval (m a p b e q : ℕ) : Bool :=
  let l := bif Nat.ble p (q /ₙ 10) then q /ₙ 10 else p +ₙ 1
  let x := a *ₙ q *ₙ e
  Nat.ble (x +ₙ q *ₙ e) (m *ₙ Nat.pow l b) ||
    Nat.ble (m *ₙ Nat.pow q b) x || seek m (x +ₙ b) b e 64 l q

def widths (w e : ℕ) (test : ℕ → Bool) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true) fun _ loop q =>
    bif Nat.ble (q *ₙ e) w then test q && loop (q *ₙ 10) else true

def once (m a w P : ℕ) : Bool :=
  bif Nat.ble (10 *ₙ a +ₙ 11) m && Nat.ble m (100 *ₙ a +ₙ 10) then
    widths w 10 (fun q => !(Nat.beq ((10 *ₙ a *ₙ q +ₙ 1) %ₙ (m -ₙ 10)) 0)) 16 P
  else true

def residue (m b : ℕ) : Bool :=
  bif Nat.beq b 2 then Nat.beq (m %ₙ 20) 8 || Nat.beq (m %ₙ 20) 12
  else Nat.beq (m %ₙ 2) (b %ₙ 2)

def repeated (m a w p P : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true) fun _ loop b t =>
    bif Nat.ble (1000 *ₙ (a +ₙ 1)) t then true else
      let e := pad b
      let good := bif Nat.ble (10 *ₙ e *ₙ (a +ₙ 1)) t then true
        else bif residue m b then widths w e (interval m a p b e) 16 P else true
      good && loop (b +ₙ 1) (t *ₙ p)

def last (m a w p P : ℕ) : Bool :=
  once m a w P &&
    (bif Nat.ble (100 *ₙ (a +ₙ 1)) (m *ₙ p) then true
     else repeated m a w p P 59 2 (m *ₙ p))

abbrev Search := ℕ → ℕ → ℕ → ℕ → Jobs

def stop (N m a w p P : ℕ) : Bool :=
  Nat.ble N (m *ₙ p *ₙ p) || Nat.ble (w +ₙ 1) (100 *ₙ P *ₙ P) ||
    (Nat.ble m (100 *ₙ a +ₙ 100) && Nat.ble N (m *ₙ p *ₙ p *ₙ p))

def expand (N : ℕ) (next : Search) (m a w p P : ℕ) : Jobs :=
  let here := Jobs.single (last m a w p P)
    (bif Nat.ble (100 *ₙ (a +ₙ 1)) (m *ₙ p) then 8 else 45)
  bif stop N m a w p P then here
  else Jobs.pair here (next m a w (bif Nat.beq p 2 then 3 else p +ₙ 2))

def powers (N : ℕ) (next : Search) (a w p P : ℕ) : ℕ → ℕ → ℕ → Jobs :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Jobs) (fun _ _ => .single true 1) fun _ loop e t =>
    let E := pad e
    let w' := w /ₙ (P *ₙ E)
    bif Nat.ble N (t *ₙ p) || Nat.ble (w' +ₙ 1) (10 *ₙ P) then .single true 1
    else .pair (expand N next t (a *ₙ E +ₙ e) w' p P)
      (loop (e +ₙ 1) (t *ₙ p))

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

end DecimalFixedPoint.Uniform
