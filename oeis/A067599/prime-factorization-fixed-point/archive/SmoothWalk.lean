import SmoothPrice
import SmoothShort

/-! # What is guaranteed by the two searches -/

namespace DecimalFixedPoint.Smooth

open Tri

variable {x y : Data} {g : Entry} {us gs : List Entry} {a b : ℕ} {f : Bool}

def Leaf (f : Bool) : List Entry → Data → Prop
  | [], x => (bif f then !(Nat.beq x.v x.c) else long x) = true
  | g::_, x => f = true ∧ stop g x = true ∧ short x = true

def Found (f : Bool) (gs : List Entry) (x y : Data) : Prop :=
  ∃ u v z w, gs = u ++ v ∧ Chain u z ∧ Chain v w ∧
      y = join z w ∧ Leaf f v (join x z)

private theorem done (hy : Chain (g::gs) y) (hf : (f && stop g x) = true)
    (hc : short x = true) : Found f (g::gs) x y := by
  exact ⟨[],g::gs,blank,y,rfl,.nil,hy,(identity_left y).symm,by
    rw [identity_right,Leaf]
    obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp hf
    exact ⟨ha,hb,hc⟩⟩

private theorem continued (hg : Proper (g::gs)) (hy : Chain (g::gs) y)
    (hh : (join x y).v*a < (join x y).s*b)
    (ht : (walk f a b (g::gs) x).accept = true) :
    Found f (g::gs) x y ∨
    (choices (walk f a b gs) a b g gs x).accept = true := by
  have hx := fits_of hg hy hh
  unfold fits at hx
  rw [walk] at ht
  simp only [Bool.cond_eq_ite,Nat.mul_eq,Nat.ble_eq,if_neg hx.not_ge] at ht
  split at ht
  · rename_i h
    left
    exact done hy h ht
  · exact Or.inr ht

theorem found (hg : Proper gs) (hy : Chain gs y)
    (hh : (join x y).v*a < (join x y).s*b)
    (ht : (walk f a b gs x).accept = true) : Found f gs x y := by
  induction hy generalizing x with
  | nil =>
    refine ⟨[],[],blank,blank,rfl,.nil,.nil,(identity_left _).symm,?_⟩
    rw [identity_right,Leaf]
    cases f <;> exact ht
  | @skip g gs y hy ih =>
    rcases continued hg (.skip hy) hh ht with h|h
    · exact h
    obtain ⟨u,v,z,w,hu,hz,hw,he,hl⟩ := ih (proper_rest hg) hh (skipped h)
    exact ⟨g::u,v,z,w,by rw [hu];rfl,.skip hz,hw,he,hl⟩
  | @take g gs y e he hb hy ih =>
    rcases continued hg (.take he hb hy) hh ht with h|h
    · exact h
    rw [← assoc] at hh
    have hh' := fits_of (proper_rest hg) hy hh
    have ha := selected (proper_head hg).1.pos he hb hh' h
    obtain ⟨u,v,z,w,hu,hz,hw,hy',hl⟩ := ih (proper_rest hg) hh ha
    refine ⟨g::u,v,join (stamp g.p e) z,w,by rw [hu];rfl,.take he hb hz,hw,?_,?_⟩
    · rw [assoc,hy']
    · rw [assoc] at hl
      exact hl

theorem backward (hg : Proper gs) (hy : Chain gs y)
    (hh : y.v*a < y.s*b) (ht : (walk false a b gs blank).accept = true) :
    long y = true := by
  obtain ⟨u,v,z,w,_,_,hw,he,hl⟩ := found hg hy (by rw [identity_left];exact hh) ht
  cases v with
  | nil =>
    cases hw
    rw [identity_right] at he
    rw [identity_left,Leaf,← he] at hl
    exact hl
  | cons g gs =>
    rw [Leaf] at hl
    exact False.elim (Bool.false_ne_true hl.1)

theorem unpack (ht : (tails (us++g::gs)).accept = true) :
    (walk false g.num g.den (g::gs) blank).accept = true := by
  induction us with
  | nil =>
    rw [List.nil_append,tails,Jobs.accept,Bool.and_eq_true] at ht
    exact ht.1
  | cons a us ih =>
    rw [List.cons_append,tails,Jobs.accept,Bool.and_eq_true] at ht
    exact ih ht.2

private theorem table_ok : ∀ t ∈ table, 0 < t.num ∧ (0 < t.den → 2 < t.p) := by
  simp only [table,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  decide

private theorem reciprocal (hx : 0 < x.s) (hd : 0 < g.den)
    (hl : stop g x = true) (hh : x.v*y.v < x.s*y.s) :
    y.v*g.num < y.s*g.den := by
  have hp : x.s*g.num ≤ x.v*g.den := Nat.ble_eq.mp hl
  apply lt_of_mul_lt_mul_left _ hx.le
  calc
    _ = (x.s*g.num)*y.v := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hp
    _ = x.v*y.v*g.den := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_right hh hd
    _ = _ := by ac_rfl

theorem exclude (h : Chain table x) (he : x.v = x.c) (hc : search.accept = true) : False := by
  have hm := he.trans_lt (h.positive proper_table).2.1
  have hb : x.v < 10^80 := hm.trans_le (h.width_bound.trans (by decide))
  rw [search,Jobs.accept,Bool.and_eq_true] at hc
  obtain ⟨u,v,s,t,hu,hs,ht,hst,hl⟩ := found proper_table h
    (by rw [identity_left,mul_one,mul_one];exact hm) hc.1
  rw [identity_left] at hl
  rw [hst] at he hm hb
  have ha := List.sublist_append_left u v
  have hd := List.sublist_append_right u v
  rw [← hu] at ha hd
  have hs' := hs.extend ha
  have ht' := ht.extend hd
  cases v with
  | nil =>
    cases ht
    rw [identity_right] at he
    rw [Leaf] at hl
    simp [he] at hl
  | cons g gs =>
    rw [Leaf] at hl
    obtain ⟨_,hstop,hshort⟩ := hl
    change s.v*t.v = s.c*t.s+t.c at he
    change s.v*t.v < s.s*t.s at hm
    have hp := ht'.positive proper_table
    obtain ⟨hs₁,hs₂,_⟩ := hs'.positive proper_table
    have hg := table_ok g (hd.subset (List.mem_cons_self ..))
    have h₀ : 0 < s.s := by omega
    have h₁ : 0 < g.den := by
      have hj : s.s*g.num ≤ s.v*g.den := Nat.ble_eq.mp hstop
      by_contra! h
      rw [show g.den=0 by omega,mul_zero] at hj
      exact (Nat.mul_pos h₀ hg.1).not_ge hj
    have hp' : Proper (g::gs) := fun a h => proper_table a (hd.subset h)
    rcases lt_or_ge s.v t.s with hh|hh
    · have hl' := reciprocal h₀ h₁ hstop hm
      have hf := hc.2
      rw [hu] at hf
      exact long_false hs' hh he (backward hp' ht hl' (unpack hf))
    · have hg' := (List.pairwise_cons.mp (ordered_table.sublist hd)).1
      have ho : ¬2 ∣ t.v := by
        apply ht.avoids hp' Nat.prime_two
        intro a h
        rcases List.mem_cons.mp h with rfl|h
        · exact hg.2 h₁
        · exact (hg.2 h₁).trans (hg' a h)
      exact short_false ((Nat.le_mul_of_pos_right _ hp.1).trans_lt hb) ht' hh ho he hshort

end DecimalFixedPoint.Smooth
