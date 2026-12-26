import PeriodCode
import Tail

/-! # A necessary test for the digit string of a prefix -/

namespace DecimalFixedPoint.ShortCycle

open OeisA67599 Tail
set_option maxRecDepth 2048
variable {m c p e t k j b : ℕ}

/-- Given a proposed first prime and the place marking its end, try one exponent width. -/
def useWidth (next : ℕ → ℕ → Bool) (m c p t b : ℕ) : Bool :=
  bif Nat.ble b t then
    let w := t/b
    let e := (c%t)/w
    bif Nat.beq e 0 then false else
      let z := p^e
      bif Nat.beq (m%z) 0 then next (m/z) (c%w) else false
  else false

def scan (next : ℕ → ℕ → Bool) (m c : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n+1, x, t =>
    bif Nat.ble 2 x then
      (bif Nat.beq (m%x) 0 then
        useWidth next m c x t 10 || useWidth next m c x t 100 || useWidth next m c x t 1000
      else false) || scan next m c n (x/10) (t*10)
    else false

/-- Truncation can only add candidates. -/
def possible : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, m, c => bif Nat.beq c 0 then Nat.beq m 1 else scan (possible n) m c 60 c 1

private theorem scanned (next : ℕ → ℕ → Bool) {x y n : ℕ}
    (hj : j < n) (ht : y*10^j=t) (hx : x/10^j=p) (hp : 2 ≤ p) (hm : p ∣ m)
    (hb : b=10 ∨ b=100 ∨ b=1000) (hu : useWidth next m c p t b = true) :
    scan next m c n x y = true := by
  induction n generalizing j x y with
  | zero => omega
  | succ n ih =>
    have h : 2 ≤ x := hp.trans (hx ▸ Nat.div_le_self x (10^j))
    rw [scan,show Nat.ble 2 x = true from Nat.ble_eq.mpr h,cond_true]
    apply Bool.or_eq_true_iff.mpr
    cases j with
    | zero =>
      simp only [pow_zero,mul_one,Nat.div_one] at ht hx
      subst y x
      left
      have hm₁ : Nat.beq (m%p) 0 = true := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hm)
      rcases hb with rfl|rfl|rfl <;> simp only [hm₁,cond_true,Bool.or_eq_true_iff] <;> tauto
    | succ j =>
      right
      exact ih (by omega : j < n) (by rw [mul_assoc,←pow_succ',ht])
        (by rw [Nat.div_div_eq_div_mul,←pow_succ',hx])

private theorem concat (n : ℕ) (l : List ℕ) (x : ℕ) :
    (l.flatMap fun p => [p,n.factorization p]).foldl concatenateNats x =
      x*(l.map (width n)).prod + code n l := by
  induction l generalizing x with
  | nil => simp [code]
  | cons r l ih =>
    simp only [code,List.flatMap_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,
      List.map_cons,List.prod_cons]
    rw [ih,ih]
    simp only [width,concatenateNats,shift]
    ring

private theorem place (n : ℕ) (l : List ℕ) : ∃ i, (l.map (width n)).prod=10^i := by
  induction l with
  | nil => exact ⟨0,rfl⟩
  | cons p l ih =>
    obtain ⟨i,hi⟩ := ih
    refine ⟨(Nat.digits 10 p).length+(Nat.digits 10 (n.factorization p)).length+i,?_⟩
    rw [pow_add,pow_add,List.map_cons,List.prod_cons,hi]
    rfl

private theorem stage (next : ℕ → ℕ → Bool) {u v w : ℕ}
    (hp : 2 ≤ p) (he : 0 < e) (he' : e < 1000)
    (ht : t = shift e * 10^w) (hm : m=p^e*u)
    (hc : c=p*t+(e*10^w+v)) (hv : v<10^w) (hc' : c<10^60)
    (hn : next u v=true) :
    scan next m c 60 c 1 = true := by
  have hb : shift e = 10 ∨ shift e = 100 ∨ shift e = 1000 := by
    have h₁ := (Nat.lt_digits_length_iff (b:=10) (k:=0) (by decide) e).mpr he
    have h₂ := (Nat.digits_length_le_iff (b:=10) (k:=3) (by decide) e).mpr he'
    unfold shift
    interval_cases (Nat.digits 10 e).length <;> decide
  have hs := shift_pos e
  have hz : 0 < t := by rw [ht];positivity
  have hg : e*10^w+v<t := by
    rw [ht]
    have h := Nat.mul_le_mul_right (10^w) (lt_shift e)
    rw [Nat.succ_mul] at h
    omega
  have hd : c/t=p := by
    rw [hc,add_comm,mul_comm p,Nat.add_mul_div_left _ _ hz,Nat.div_eq_of_lt hg,zero_add]
  have hx : c%t=e*10^w+v := by rw [hc,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hg]
  have hlt : t<10^60 := by
    have := Nat.le_mul_of_pos_left t (show 0<p by omega)
    omega
  let d := (Nat.digits 10 e).length+w
  have hd₁ : 10^d=t := by rw [show d = _+w from rfl,pow_add,ht];rfl
  have hd₂ : d<60 := by
    by_contra! hi
    have hh := Nat.pow_le_pow_right (by decide : 0 < 10) hi
    omega
  have hm₁ : p ∣ m := by
    rw [hm]
    exact dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
  apply scanned next hd₂ (by rw [one_mul,hd₁]) (by rw [hd₁,hd]) hp hm₁ hb
  have hw : t / shift e = 10^w := by rw [ht,Nat.mul_div_cancel_left _ hs]
  have hl : shift e ≤ t := by rw [ht];exact Nat.le_mul_of_pos_right _ (by positivity)
  have hq : c%10^w=v := by
    rw [hc,ht,←mul_assoc,←add_assoc,←add_mul,add_comm,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hv]
  have hq₁ : (c%t)/10^w=e := by
    rw [hx,add_comm,mul_comm e,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hv,zero_add]
  have hq₂ : m%p^e=0 := Nat.mod_eq_zero_of_dvd (by rw [hm];exact dvd_mul_right _ _)
  have hq₃ : m/p^e=u := by rw [hm,Nat.mul_div_cancel_left _ (by positivity)]
  simp only [useWidth,Nat.ble_eq.mpr hl,cond_true,hw,hq₁,hq₂,hq₃,hq,hn]
  simp only [Bool.cond_eq_ite,Nat.beq_eq,if_neg he.ne',if_true]


private theorem pass (n : ℕ) (l : List ℕ) (f : ℕ)
    (hl : ∀ p ∈ l, 2 ≤ p ∧ 0 < n.factorization p ∧ n.factorization p < 1000)
    (hc : code n l < 10^60) :
    possible f (value n l) (code n l) = true := by
  induction l generalizing f with
  | nil =>
    cases f <;> rfl
  | cons p l ih =>
    obtain ⟨hp,he,he'⟩ := hl p List.mem_cons_self
    obtain ⟨w,hw⟩ := place n l
    have hv : code n l < 10^w := by
      simpa only [code,hw,zero_add,one_mul] using blocks_lt n l 0
    let e := n.factorization p
    let t := shift e*10^w
    have h : code n (p::l) = p*t+(e*10^w+code n l) := by
      unfold code
      simp only [List.flatMap_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [concat,hw]
      simp only [concatenateNats,t,e,shift,code]
      ring
    have hp' : 0 < t := Nat.mul_pos (shift_pos e) (by positivity)
    have hz : 0 < code n (p::l) := by rw [h];positivity
    have hv' : value n (p::l) = p^e*value n l := rfl
    cases f with
    | zero => rfl
    | succ f =>
      have hn := ih f (fun q hq => hl q (List.mem_cons_of_mem p hq)) (by omega)
      simp only [possible,Bool.cond_eq_ite,Nat.beq_eq,if_neg hz.ne']
      exact stage _ hp he he' rfl hv' h hv hc hn

theorem genuine (hm : 2 ≤ m) (hu : m < 10^60) (ha : a m < 10^60) (f : ℕ) :
    possible f m (a m) = true := by
  let l := m.primeFactorsList.dedup
  have hv : value m l = m := by
    have h' : l.toFinset = m.primeFactors := by
      ext p
      simp only [l,Nat.primeFactors,List.mem_toFinset,List.mem_dedup]
    unfold value
    rw [← List.prod_toFinset _ (List.nodup_dedup _),h']
    exact (Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)).symm
  have hc : code m l = a m := by
    simp only [code,l,a,if_neg (not_lt.mpr hm),Nat.primeFactorsList_count_eq]
  have hl (p : ℕ) (hp : p ∈ l) : 2 ≤ p ∧ 0 < m.factorization p ∧ m.factorization p<1000 := by
    have h := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.mem_dedup.mp hp)
    have h₀ := (Nat.prime_of_mem_primeFactors h).two_le
    refine ⟨h₀,exponent_pos hm h,?_⟩
    by_contra! hf
    have hd := Nat.le_of_dvd (by omega : 0 < m) (Nat.ordProj_dvd m p)
    have h₁ : 2^200 ≤ p^(m.factorization p) :=
      (Nat.pow_le_pow_left h₀ _).trans (Nat.pow_le_pow_right (by omega) (show 200 ≤ m.factorization p by omega))
    change p^(m.factorization p) ≤ m at hd
    have : 10^60 ≤ 2^200 := by decide
    omega
  simpa only [hv,hc] using pass m l f hl (hc.symm ▸ ha)

end DecimalFixedPoint.ShortCycle
