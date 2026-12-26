import SparseDigits
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Positivity

/-! # Three decimal terms after reduction modulo A·10^D+1 -/

namespace DecimalFixedPoint.SparseDigits

variable {A D N t q a b c r s u n : ℕ}

private theorem extract (hA : A=37 ∨ A=74) (ha : 0<a) (ha' : a<10)
    (hb : 0<b) (hb' : b<10) (hc : 0<c) (hc' : c<10) (hn : 0<n) (hrs : s≤r)
    (he : a*10^r+b*10^s=c*10^u*A^n) : n=1 ∧ allowed A c := by
  have hr : s<r := by
    by_contra! h
    have hp : Nat.Prime 37 := by decide
    have hd : 37 ∣ (a+b)*10^s := by
      rw [show r=s by omega] at he
      rw [add_mul,he]
      exact dvd_mul_of_dvd_right (dvd_pow (by omega : 37 ∣ A) hn.ne') _
    rcases hp.dvd_mul.mp hd with h₁|h₁
    · omega
    have := hp.dvd_of_dvd_pow h₁
    omega
  have h : 10^s*(a*10^(r-s)+b)=10^u*(c*A^n) := by
    rw [mul_add,mul_left_comm (10^s) a,← pow_add,Nat.add_sub_of_le hrs]
    rw [mul_comm (10^s) b,he]
    ring
  have hu : u ≤ s := by
    by_contra! h'
    have hd : 10^(s+1) ∣ 10^s*(a*10^(r-s)+b) := by
      rw [h]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 10 h') _
    rw [pow_succ] at hd
    have h₁ := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<10^s) hd
    have h₂ := dvd_mul_of_dvd_right (dvd_pow_self 10 (by omega : r-s≠0)) a
    have := (Nat.dvd_add_iff_right h₂).mp h₁
    omega
  refine two_digits hA ha ha' hb hb' hc hc' hn (z:=s-u) (w:=r-s) ?_
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<10^u)
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hu,h]

structure Mark (D t N : ℕ) where
  c : ℕ
  i : ℕ
  r : ℕ
  n : ℕ
  lo : 0 < c
  hi : c < 10
  eqn : i+t+n*D=r+N*D

def Mark.value (x : Mark D t N) : ℕ := x.c*10^x.i
def Mark.small (x : Mark D t N) : ℕ := x.c*10^x.r
def Mark.folded (x : Mark D t N) (A : ℕ) : ℤ := (x.small:ℤ)*(-(A:ℤ))^x.n

theorem Mark.pos (x : Mark D t N) : 0<x.small :=
  Nat.mul_pos x.lo (by positivity)

theorem Mark.shift (x : Mark D t N) : x.value*10^(t+x.n*D)=x.small*10^(N*D) := by
  unfold Mark.value Mark.small
  rw [mul_assoc,← pow_add,← add_assoc,x.eqn,pow_add,mul_assoc]

private theorem same (hA : A=37 ∨ A=74) (x y z : Mark D t N)
    (hxy : x.n ≤ y.n) (hyz : y.n ≤ z.n)
    (he : x.folded A + y.folded A + z.folded A = 0) :
    x.n=y.n ∧ z.n=x.n+1 ∧ allowed A z.c ∧ x.small+y.small=z.small*A := by
  have ha : (-(A:ℤ)) ≠ 0 := by omega
  let j := y.n-x.n
  let k := z.n-x.n
  have hj : y.n=x.n+j := by unfold j;omega
  have hk : z.n=x.n+k := by unfold k;omega
  have hc : (x.small:ℤ)+y.small*(-(A:ℤ))^j+z.small*(-(A:ℤ))^k=0 := by
    apply mul_left_cancel₀ (pow_ne_zero x.n ha)
    unfold Mark.folded at he
    rw [hj,hk,pow_add,pow_add] at he
    rw [mul_zero,← he]
    ring
  have hj₀ : j=0 := by
    by_contra! h
    have h1 : ((A:ℕ):ZMod 37)=0 := by rcases hA with rfl|rfl <;> decide
    have h2 := congrArg (fun v : ℤ => (v:ZMod 37)) hc
    push_cast at h2
    rw [h1,neg_zero,zero_pow h,zero_pow (by omega : k≠0)] at h2
    simp only [mul_zero,add_zero] at h2
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp h2
    have hp : Nat.Prime 37 := by decide
    rcases hp.dvd_mul.mp (show 37 ∣ x.c*10^x.r from hd) with h₁|h₁
    · have := x.lo; have := x.hi; omega
    have := hp.dvd_of_dvd_pow h₁
    omega
  rw [hj₀,pow_zero,mul_one] at hc
  have hk₀ : 0 < k := by
    by_contra! h
    rw [show k=0 by omega,pow_zero,mul_one] at hc
    have := x.pos
    omega
  have hval : x.small + y.small = z.small*A^k := by
    have hv := congrArg Int.natAbs (eq_neg_of_add_eq_zero_left hc)
    rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,
      ← Int.natCast_add, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast] at hv
    exact hv
  have h : k=1 ∧ allowed A z.c := by
    rcases le_total y.r x.r with h|h
    · exact extract hA x.lo x.hi y.lo y.hi z.lo z.hi hk₀ h hval
    rw [add_comm] at hval
    exact extract hA y.lo y.hi x.lo x.hi z.lo z.hi hk₀ h hval
  rw [h.1,pow_one] at hval
  exact ⟨by omega, by omega,h.2,hval⟩


def canonical (A D u : ℕ) : Prop :=
  ∃ c k : ℕ, allowed A c ∧ u=c*10^k*(A*10^D+1)

private theorem ordered (hA : A=37 ∨ A=74) (x y z : Mark D t N)
    (hxy : x.n ≤ y.n) (hyz : y.n ≤ z.n)
    (he : x.folded A + y.folded A + z.folded A = 0) :
    canonical A D (x.value+y.value+z.value) := by
  obtain ⟨h₁,h₂,hc,hs⟩ := same hA x y z hxy hyz he
  have hy := y.shift
  rw [← h₁] at hy
  have hz := z.shift
  rw [h₂,add_mul,one_mul] at hz
  have hit : x.value + y.value = z.value * 10^D * A := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0<10^(t+x.n*D))
    rw [add_mul,x.shift,hy,← add_mul,hs,
      show z.value*10^D*A*10^(t+x.n*D)=z.value*10^(t+(x.n*D+D))*A by
        rw [← add_assoc t,pow_add]
        ring,hz]
    ring
  refine ⟨z.c,z.i,hc,?_⟩
  rw [hit]
  unfold Mark.value
  ring

theorem shape (hA : A=37 ∨ A=74) (x y z : Mark D t N)
    (he : x.folded A + y.folded A + z.folded A = 0) :
    canonical A D (x.value+y.value+z.value) := by
  have perm (u v w : Mark D t N) (huv : u.n ≤ v.n) (hvw : v.n ≤ w.n)
      (ha : u.folded A+v.folded A+w.folded A=x.folded A+y.folded A+z.folded A)
      (hb : u.value+v.value+w.value=x.value+y.value+z.value) :
      canonical A D (x.value+y.value+z.value) := by
    rw [←hb]
    exact ordered hA u v w huv hvw (ha.trans he)
  rcases le_total x.n y.n with hxy|hyx
  · rcases le_total y.n z.n with hyz|hzy
    · exact ordered hA x y z hxy hyz he
    rcases le_total x.n z.n with hxz|hzx
    · exact perm x z y hxz hzy (by ring) (by ring)
    exact perm z x y hzx hxy (by ring) (by ring)
  rcases le_total x.n z.n with hxz|hzx
  · exact perm y x z hyx hxz (by ring) (by ring)
  rcases le_total y.n z.n with hyz|hzy
  · exact perm y z x hyz hzx (by ring) (by ring)
  exact perm z y x hzy hyx (by ring) (by ring)

end DecimalFixedPoint.SparseDigits
