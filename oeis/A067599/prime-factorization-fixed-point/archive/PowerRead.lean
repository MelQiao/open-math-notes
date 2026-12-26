import Tail
import Mathlib.Data.Nat.Prime.Factorial

/-! # A necessary test for decoding a prescribed string, from the right -/

namespace DecimalFixedPoint.PowerRead

open OeisA67599 Tail

/-- Given the last exponent e, try each width for the last prime.
    Partial candidates raw % y can only increase as y is multiplied by ten. -/
def seek (next : ℕ → ℕ → ℕ → Bool) (U M raw e limit : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, y =>
    let p := raw%y
    let z := M*p^e
    bif Nat.ble y (10*raw) && Nat.ble (p+1) limit && Nat.ble z U then
      (Nat.ble 2 p && (Nat.ble p 47 || Nat.beq (Nat.gcd p (Nat.factorial 47)) 1) &&
        next (raw/y) z p) || seek next U M raw e limit n (y*10)
    else false

def width (next : ℕ → ℕ → ℕ → Bool) (U M c limit w : ℕ) : Bool :=
  let e := c%w
  let raw := c/w
  bif Nat.ble w (10*e) && Nat.beq (Nat.gcd raw 10) 1 then
    seek next U M raw e limit 258 1
  else false

/-- U bounds the product. M includes the primes already read. The value
    S is the one allowed product for this ray. At depth zero we accept
    everything, so limiting the depth cannot produce false exclusions. -/
def other (U S : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n+1, c, M, limit =>
    bif Nat.beq c 0 then Nat.ble (U+1) (10*M) && !Nat.beq M S
    else
      width (other U S n) U M c limit 10 ||
      width (other U S n) U M c limit 100 ||
      width (other U S n) U M c limit 1000

def bad (S c : ℕ) : Bool :=
  other (100*c+10) S 128 c 1 (100*c+11)

variable {p e U M limit raw n k y c S : ℕ}

private theorem seek_true (next : ℕ → ℕ → ℕ → Bool)
    (hp : p.Prime) (hl : p<limit) (hU : M*p^e≤U)
    (hy : 0<y) (hn : k<n) (hb : y*10^k ≤ 10*raw) (hr : raw%(y*10^k)=p)
    (hm : next (raw/(y*10^k)) (M*p^e) p=true) :
    seek next U M raw e limit n y = true := by
  induction n generalizing y k with
  | zero => omega
  | succ n ih =>
    have h₁ : y≤10*raw := (Nat.le_mul_of_pos_right _ (by positivity)).trans hb
    have h₂ : raw%y ≤ p := by
      rw [← hr,← Nat.mod_mod_of_dvd raw (dvd_mul_right y (10^k))]
      exact Nat.mod_le _ _
    have h₃ := Nat.mul_le_mul_left M (Nat.pow_le_pow_left h₂ e)
    rw [seek]
    simp only [Nat.ble_eq.mpr h₁,Nat.ble_eq.mpr (show raw%y+1≤limit by omega),
      Nat.ble_eq.mpr (show M*(raw%y)^e≤U by omega),Bool.true_and,cond_true,Bool.or_eq_true]
    cases k with
    | zero =>
      left
      simp only [pow_zero,mul_one] at hr hm
      rw [hr]
      have h₄ := hp.two_le
      have h₅ : p≤47 ∨ p.gcd (Nat.factorial 47)=1 := by
        rcases le_or_gt p 47 with h|h
        · exact .inl h
        exact .inr (hp.coprime_factorial_of_lt h)
      simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq,hm,h₄,h₅,and_self]
    | succ k =>
      right
      rw [pow_succ',←mul_assoc] at hb hr hm
      exact ih (by positivity) (by omega : k<n) hb hr hm


private theorem width_true (next : ℕ → ℕ → ℕ → Bool) {v : ℕ}
    (hp : p.Prime) (ht : p.Coprime 10) (hl : p<limit) (hs : p<10^257)
    (hU : M*p^e≤U) (he : 1≤e) (hc : c=(v*shift p+p)*shift e+e)
    (hm : next v (M*p^e) p=true) :
    width next U M c limit (shift e)=true := by
  have hw : c%shift e=e := by
    rw [hc,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (lt_shift e)]
  have hw' : c/shift e=v*shift p+p := by
    rw [hc,add_comm,mul_comm _ (shift e),Nat.add_mul_div_left _ _ (shift_pos _),
      Nat.div_eq_of_lt (lt_shift e),zero_add]
  have hco : (v*shift p+p).Coprime 10 := by
    have hd := dvd_mul_of_dvd_right (shift_dvd hp.pos) v
    exact ((Nat.coprime_add_iff_right hd).mpr ht.symm).symm
  have hk := (Nat.digits_length_le_iff (b:=10) (by decide) p).mpr hs
  have hv : (v*shift p+p)%shift p=p := by
    rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (lt_shift p)]
  have hv' : (v*shift p+p)/shift p=v := by
    rw [add_comm,mul_comm _ (shift p),Nat.add_mul_div_left _ _ (shift_pos _),
      Nat.div_eq_of_lt (lt_shift p),zero_add]
  unfold width
  simp only [hw,hw',Nat.ble_eq.mpr (shift_le he),Nat.beq_eq.mpr (show _=1 from hco),
    Bool.true_and,cond_true]
  apply seek_true next hp hl hU (by decide) (show (Nat.digits 10 p).length<258 by omega)
  · rw [one_mul]
    exact (shift_le hp.pos).trans (Nat.mul_le_mul_left _ (Nat.le_add_left p _))
  · rwa [one_mul]
  rw [one_mul]
  exact hv'.symm ▸ hm

theorem read_last {v t : ℕ}
    (hp : p.Prime) (ht : p.Coprime 10) (hl : p<limit) (hs : p<10^257)
    (hU : M*p^e≤U) (he : 1≤e) (he' : e<1000) (hc : c=(v*shift p+p)*shift e+e)
    (hm : other U S t v (M*p^e) p=true) : other U S (t+1) c M limit=true := by
  have h₁ := (Nat.lt_digits_length_iff (b:=10) (k:=0) (by decide) e).mpr he
  have h₂ := (Nat.digits_length_le_iff (b:=10) (k:=3) (by decide) e).mpr he'
  have hw : shift e = 10 ∨ shift e = 100 ∨ shift e = 1000 := by
    unfold shift
    interval_cases (Nat.digits 10 e).length <;> decide
  have h := width_true _ hp ht hl hs hU he hc hm
  have h₃ : c ≠ 0 := by omega
  rw [other]
  simp only [Bool.cond_eq_ite,Nat.beq_eq,if_neg h₃,Bool.or_eq_true]
  rcases hw with hw|hw|hw <;> rw [hw] at h <;> tauto

end DecimalFixedPoint.PowerRead
