import SmoothData

/-! # The product determines the selected blocks -/

namespace DecimalFixedPoint.Smooth

variable {p e m n : ℕ} {x y : Data} {g : Entry} {gs : List Entry}

def Ordered (gs : List Entry) : Prop := gs.Pairwise fun a b => a.p < b.p

theorem ordered_table : Ordered table := by
  unfold Ordered table
  decide +kernel

theorem Chain.avoids (h : Chain gs y) (hg : Proper gs) (hp : p.Prime)
    (hl : ∀ t ∈ gs, p < t.p) : ¬p ∣ y.v := by
  induction h with
  | nil => exact hp.not_dvd_one
  | skip _ ih => exact ih (proper_rest hg) (fun t ht => hl _ (List.mem_cons_of_mem _ ht))
  | @take g gs y e _ _ _ ih =>
    have hb := proper_head hg
    simp only [join,stamp,Nat.mul_eq,rawPow,hp.dvd_mul]
    rintro (h|h)
    · have := (Nat.prime_dvd_prime_iff_eq hp hb.1).mp (hp.dvd_of_dvd_pow h)
      exact (hl g (List.mem_cons_self ..)).ne this
    · exact ih (proper_rest hg) (fun t ht => hl _ (List.mem_cons_of_mem _ ht)) h

private theorem strip_step (p n m : ℕ) :
    strip p (n+1) m =
      bif Nat.beq (m%p) 0 then ((strip p n (m/p)).1,(strip p n (m/p)).2+1)
      else (m,0) := rfl

theorem strip_prime (hp : 0 < p) (hm : ¬p ∣ m) (he : e ≤ n) :
    strip p n (p^e*m) = (m,e) := by
  induction n generalizing e with
  | zero =>
    have := show e = 0 by omega
    simp [this,strip]
  | succ n ih =>
    cases e with
    | zero =>
      have hz : m%p ≠ 0 := mt Nat.dvd_of_mod_eq_zero hm
      simp [strip,rawMod,Nat.beq_eq,Bool.cond_eq_ite,hz]
    | succ e =>
      have h := ih (show e ≤ n by omega)
      rw [pow_succ',mul_assoc]
      simp only [strip_step,Nat.beq_eq,Bool.cond_eq_ite,Nat.mul_mod_right,
        Nat.mul_div_cancel_left _ hp,if_true,h]

theorem Chain.read (h : Chain gs x) (hg : Proper gs) (ho : Ordered gs) :
    decode gs x.v = x.c ∧ decode.place gs x.v = x.s := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @skip g gs y h ih =>
    obtain ⟨hl,hr⟩ := List.pairwise_cons.mp ho
    have hq := proper_rest hg
    have hp := (proper_head hg).1
    have ht := strip_prime hp.pos (h.avoids hq hp hl) (show 0 ≤ 131 by omega)
    rw [pow_zero,one_mul] at ht
    simp only [decode,decode.place,ht,Nat.beq_eq,Bool.cond_eq_ite,if_true]
    exact ih hq hr
  | @take g gs y e he hh h ih =>
    obtain ⟨hl,hr⟩ := List.pairwise_cons.mp ho
    have hq := proper_rest hg
    have hp := (proper_head hg).1
    have ht := strip_prime hp.pos (h.avoids hq hp hl) hh
    obtain ⟨ha,hb⟩ := ih hq hr
    simp only [join,stamp,rawPow,Nat.mul_eq,Nat.add_eq,decode,decode.place,ht,
      Nat.beq_eq,Bool.cond_eq_ite,if_neg (show e ≠ 0 by omega),ha,hb,and_self]

theorem Chain.smooth (h : Chain table x) : smooth x.v = true := by
  simpa only [Smooth.smooth,Nat.beq_eq,rawMod] using Nat.mod_eq_zero_of_dvd h.divides

theorem long_recover (hp : x.v < y.s) (he : x.v*y.v = x.c*y.s+y.c)
    (ha : (m*y.v)%y.s = 1) : y.c*m%y.s = x.v := by
  have h₁ : x.v*y.v ≡ y.c [MOD y.s] := by
    unfold Nat.ModEq
    rw [he,add_comm,Nat.add_mul_mod_self_right]
  have h₂ : m*y.v ≡ 1 [MOD y.s] := by
    unfold Nat.ModEq
    exact ha.trans (Nat.mod_eq_of_lt (ha ▸ Nat.mod_lt (m*y.v)
      (by omega : 0 < y.s) : 1 < y.s)).symm
  have h : y.c*m ≡ x.v*1 [MOD y.s] := (h₁.mul_right m).symm.trans (by
    rw [mul_assoc,mul_comm y.v m]
    exact h₂.mul_left x.v)
  rw [mul_one] at h
  exact Eq.trans h (Nat.mod_eq_of_lt hp)

theorem long_false (hx : Chain table x) (hp : x.v < y.s)
    (he : x.v*y.v = x.c*y.s+y.c) (ha : long y = true) : False := by
  have hx' := (hx.positive proper_table).1
  have h₁ := (hx.read proper_table ordered_table).1
  simp only [long,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.mul_eq,
    Nat.add_eq,rawMod] at ha
  rcases ha with h|⟨h,k⟩
  · omega
  · rw [long_recover hp he h] at k
    have hr : Nat.beq (x.v*y.v) (x.c*y.s+y.c) = true := Nat.beq_eq.mpr he
    simp [show x.v ≠ 0 by omega,hx.smooth,h₁,hr] at k

end DecimalFixedPoint.Smooth
