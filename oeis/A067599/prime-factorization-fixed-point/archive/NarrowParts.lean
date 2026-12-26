import NarrowScan
import TriBatch

/-! # Dividing the sixteen-digit search at the smallest prime and its exponent -/

namespace DecimalFixedPoint.Narrow

open Tri (Jobs)

def bound : ℕ := 10^16

def atPower (p e : ℕ) : Jobs :=
  Uniform.expand bound (tree bound 8) (p^e) (10*p+e) (10^14) p 10

def fromPower (p e : ℕ) : Jobs :=
  powers bound (tree bound 8) p bound p 10 (61-e) e (p^e)

def block (i : ℕ) : Jobs :=
  sweep bound (tree bound 8) 1 0 bound i (3+2^(i+1))

def blocks (i : ℕ) : ℕ → Jobs
  | 0 => .single true 0
  | k+1 => .pair (blocks i k) (block (i+k))

private theorem same {u v : Jobs} (h : v.accept = true) (e : u = v) :
    u.accept = true := by rw [e,h]

private theorem attach {i k : ℕ}
    (h : (sweep bound (tree bound 8) 1 0 bound i 3).accept = true)
    (hb : (blocks i k).accept = true) :
    (sweep bound (tree bound 8) 1 0 bound (i+k) 3).accept = true := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [blocks,Jobs.accept,Bool.and_eq_true] at hb
    exact same (Jobs.split (ih hb.1) hb.2) rfl

elab "checkPower" p:num e:num : tactic =>
  Tri.certify 12000 (atPower p.getNat e.getNat)
elab "checkRest" p:num e:num : tactic =>
  Tri.certify 12000 (fromPower p.getNat e.getNat)
elab "checkBlocks" i:num k:num : tactic =>
  Tri.certify 12000 (blocks i.getNat k.getNat)

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

theorem assemble
    (p21 : (atPower 2 1).accept = true)
    (p22 : (atPower 2 2).accept = true)
    (p23 : (atPower 2 3).accept = true)
    (p24 : (atPower 2 4).accept = true)
    (p25 : (atPower 2 5).accept = true)
    (p26 : (atPower 2 6).accept = true)
    (p27 : (atPower 2 7).accept = true)
    (p28 : (atPower 2 8).accept = true)
    (p29 : (atPower 2 9).accept = true)
    (p210 : (fromPower 2 10).accept = true)
    (p31 : (atPower 3 1).accept = true)
    (p32 : (atPower 3 2).accept = true)
    (p33 : (atPower 3 3).accept = true)
    (p34 : (fromPower 3 4).accept = true)
    (p5 : (trial bound (tree bound 8) 1 0 bound 5).accept = true)
    (p7 : (trial bound (tree bound 8) 1 0 bound 7).accept = true)
    (small : (blocks 2 3).accept = true)
    (large : (blocks 5 18).accept = true) :
    (all bound).accept = true := by
  have ht : (trial bound (tree bound 8) 1 0 bound 2).accept = true :=
    same (Jobs.split p21 (Jobs.split p22 (Jobs.split p23 (Jobs.split p24
      (Jobs.split p25 (Jobs.split p26 (Jobs.split p27 (Jobs.split p28 (Jobs.split p29 p210))))))))) rfl
  have hu : (trial bound (tree bound 8) 1 0 bound 3).accept = true :=
    same (Jobs.split p31 (Jobs.split p32 (Jobs.split p33 p34))) rfl
  have h₉ : (trial bound (tree bound 8) 1 0 bound 9).accept = true := rfl
  have ho : (sweep bound (tree bound 8) 1 0 bound 2 3).accept = true :=
    same (Jobs.split (Jobs.split hu p5) (Jobs.split p7 h₉)) rfl
  exact same (Jobs.split ht (attach (attach ho small) large)) rfl

end DecimalFixedPoint.Narrow
