import TriMod

/-!
# Certificate format for p^u r^v q

A table key is the numerical prefix m. A negative entry rejects all
widths. A positive entry records a full progression, an optional
divisor of every term and divisors of any remaining short terms.
-/

namespace DecimalFixedPoint.Tri

def scale (r : ℕ) : ℕ :=
  if r < 10 then 10 else if r < 100 then 100 else if r < 1000 then 1000
  else if r < 10000 then 10000 else 100000

def coeff (p u r v : ℕ) : ℕ :=
  10*(((p*(if u < 10 then 10 else 100)+u)*scale r+r)*10+v)

structure Family where
  p : ℕ
  u : ℕ
  r : ℕ
  v : ℕ
  d : ℕ
  h : ℕ
  deriving DecidableEq

def Family.m (x : Family) := x.p^x.u*x.r^x.v
def Family.c (x : Family) := coeff x.p x.u x.r x.v
def Family.term (x : Family) (i : ℕ) := (x.c*10^(x.d+x.h*i)+1)/(x.m-10)

def checkOrder (b h : ℕ) (ps : List ℕ) : Bool :=
  decide (1 ≤ h ∧ h < 16^9 ∧ ps.prod = h ∧ powMod b 10 9 h = 1%b) &&
    ps.all fun p => primeTest p && decide (powMod b 10 9 (h/p) ≠ 1%b)

def divisible (b c d : ℕ) : Bool :=
  decide (d < 16^9 ∧ (c*powMod b 10 9 d+1)%b = 0)

def proper (b c d f : ℕ) : Bool :=
  decide (1 < f ∧ 40 ≤ d ∧ b*f ≤ c*10^40) && divisible (b*f) c d

def short (b c h : ℕ) : ℕ → List ℕ → Bool
  | d, [] => decide (158993 ≤ d)
  | d, f :: fs => proper b c d f && short b c h (d+h) fs

structure Record where
  x : Family
  ps : List ℕ
  f : ℕ
  fs : List ℕ

def Record.valid (w : Record) : Bool :=
  let x := w.x
  let b := x.m-10
  primeTest x.p && primeTest x.r &&
    decide (x.p < x.r ∧ x.r < 100000 ∧ 1 ≤ x.u ∧ x.u ≤ 12 ∧ 2 ≤ x.v ∧ x.v ≤ 7 ∧
      (2 ≤ x.u ∨ 3 ≤ x.v) ∧ x.c+10 < x.m ∧ b ≤ 10*x.c ∧ 40 ≤ x.d ∧ x.d ≤ x.h) &&
    divisible b x.c x.d && checkOrder b x.h w.ps &&
    (if w.f = 0 then short b x.c x.h x.d w.fs
     else proper b x.c x.d w.f && decide (powMod (b*w.f) 10 9 x.h = 1%(b*w.f)))

inductive Answer where
  | no (t g : ℕ)
  | yes (w : Record)

inductive Tree where
  | leaf
  | node (m : ℕ) (result : Answer) (left right : Tree)

namespace Tree

def get : Tree → ℕ → Answer
  | .leaf, _ => .no 0 0
  | .node m a l r, k => if k < m then l.get k else if k = m then a else r.get k

def rows : Tree → List Record
  | .leaf => []
  | .node _ a l r =>
    match a with
    | .no _ _ => l.rows ++ r.rows
    | .yes w => w :: (l.rows ++ r.rows)

def valid : Tree → Bool
  | .leaf => true
  | .node _ a l r =>
    (match a with | .no _ _ => true | .yes w => w.valid) && l.valid && r.valid

def live (t : Tree) := (t.rows.filter (fun w => w.f == 0)).map Record.x

theorem get_mem {t : Tree} {m : ℕ} {w : Record} (h : t.get m = .yes w) : w ∈ t.rows := by
  induction t with
  | leaf => simp [get] at h
  | node n a l r ih₁ ih₂ =>
    rw [get] at h
    split at h
    · have hw := ih₁ h
      cases a <;> simp [rows,hw]
    · split at h
      · subst a
        simp [rows]
      · have hw := ih₂ h
        cases a <;> simp [rows,hw]

theorem sound {t : Tree} {w : Record} (h : t.valid = true) (hw : w ∈ t.rows) :
    w.valid = true := by
  induction t with
  | leaf => simp [rows] at hw
  | node m a l r ih₁ ih₂ =>
    simp only [valid,Bool.and_eq_true] at h
    cases a with
    | no =>
      simp only [rows,List.mem_append] at hw
      exact hw.elim (ih₁ h.1.2) (ih₂ h.2)
    | yes v =>
      simp only [rows,List.mem_cons,List.mem_append] at hw
      rcases hw with rfl | hw | hw
      · exact h.1.1
      · exact ih₁ h.1.2 hw
      · exact ih₂ h.2 hw

theorem live_iff {x : Family} {t : Tree} :
    x ∈ t.live ↔ ∃ w ∈ t.rows, w.f = 0 ∧ w.x = x := by
  simp [live,and_assoc]

end Tree

def covered (t : Tree) (m c p u r v : ℕ) : Bool :=
  match t.get m with
  | .no e g => reject (m-10) c e g
  | .yes w => decide (w.x.p = p ∧ w.x.u = u ∧ w.x.r = r ∧ w.x.v = v)

theorem found {t : Tree} {m c p u r v d : ℕ} (h : covered t m c p u r v = true)
    (hc : c+10 < m) (hd : m-10 ∣ c*10^d+1) :
    ∃ w ∈ t.rows, w.x.p = p ∧ w.x.u = u ∧ w.x.r = r ∧ w.x.v = v := by
  unfold covered at h
  cases he : t.get m with
  | no e g =>
    rw [he] at h
    exact (reject_sound h (by omega) hd).elim
  | yes w =>
    rw [he] at h
    exact ⟨w,Tree.get_mem he,of_decide_eq_true h⟩

end DecimalFixedPoint.Tri
