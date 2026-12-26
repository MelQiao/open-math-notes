import SparseArc
import SparseFold

/-! # A weighted rotation gives a larger range of three-term multiples -/

namespace DecimalFixedPoint.SparseDigits

variable {A D K M N t q a b c i j k : ℕ}

private theorem position (ha : 0<a) (ha' : a<10) (hi : (i+t)/D ≤ N)
    (hp : A^(N-(i+t)/D) ≤ 10^K) (hr : (i+t)%D+K ≤ D-5) :
    ∃ x : Mark D t N, x.value=a*10^i ∧ (x.folded A).natAbs ≤ 9*10^(D-5) := by
  have h : i+t+(N-(i+t)/D)*D=(i+t)%D+N*D := by
    have h₁ := Nat.mod_add_div (i+t) D
    have h₂ := Nat.mul_le_mul_left D hi
    rw [mul_comm _ D,Nat.mul_sub,mul_comm N D]
    omega
  let x : Mark D t N := ⟨a,i,(i+t)%D,N-(i+t)/D,ha,ha',h⟩
  refine ⟨x,rfl,?_⟩
  unfold Mark.folded
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_natCast]
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right (10^((i+t)%D)) (show a≤9 by omega)) hp)
  rw [mul_assoc,←pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr)

private theorem top (hA : A=37 ∨ A=74) (hd : q ∣ A*10^D+1)
    (hq : 10^(D-2)≤q) (hK : 2*K+20≤D) (hm : A^M ≤ 10^K)
    (ha : 0<a) (ha' : a<10) (hb : 0<b) (hb' : b<10) (hc : 0<c) (hc' : c<10)
    (hi : i<D*M) (hj : j ≤ i) (hk : k ≤ i)
    (hp : q ∣ a*10^i+b*10^j+c*10^k) :
    canonical A D (a*10^i+b*10^j+c*10^k) := by
  obtain ⟨t,ht,hr,hs,hu⟩ := rotate_half (by omega : 14≤D) i j k
  let N := (i+t)/D
  have hn : N≤M := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<D)).mpr
    rw [mul_comm,Nat.mul_succ]
    omega
  have lower (v : ℕ) : A^(N-v) ≤ 10^K :=
    (Nat.pow_le_pow_right (by omega : 0<A) ((Nat.sub_le N v).trans hn)).trans hm
  obtain ⟨x,hx,hx'⟩ := position (A:=A) (i:=i) (N:=N) (t:=t) (D:=D) (K:=0)
    ha ha' le_rfl (by unfold N;rw [Nat.sub_self,pow_zero,pow_zero]) (by omega)
  obtain ⟨y,hy,hy'⟩ := position (i:=j) (t:=t) (D:=D) hb hb'
    (Nat.div_le_div_right (Nat.add_le_add_right hj _)) (lower _) (by omega)
  obtain ⟨z,hz,hz'⟩ := position (i:=k) (t:=t) (D:=D) hc hc'
    (Nat.div_le_div_right (Nat.add_le_add_right hk _)) (lower _) (by omega)
  rw [←hx,←hy,←hz] at hp ⊢
  apply shape hA x y z (folded_zero hd x y z hp _)
  rw [show D-2=D-5+3 by omega,pow_add] at hq
  norm_num only [show 10^3 = (1000:ℕ) by decide] at hq
  have : 0 < 10^(D-5) := by positivity
  omega

theorem half_bound (hA : A=37 ∨ A=74) (hd : q ∣ A*10^D+1)
    (hq : 10^(D-2)≤q) (hK : 2*K+20≤D) (hm : A^M ≤ 10^K)
    (ha : 0<a) (ha' : a<10) (hb : 0<b) (hb' : b<10) (hc : 0<c) (hc' : c<10)
    (hi : i<D*M) (hj : j<D*M) (hk : k<D*M)
    (hp : q ∣ a*10^i+b*10^j+c*10^k) :
    canonical A D (a*10^i+b*10^j+c*10^k) := by
  by_cases h : i≤k ∧ j≤k
  · rw [add_comm _ (c*10^k),←add_assoc] at hp ⊢
    exact top hA hd hq hK hm hc hc' ha ha' hb hb' hk h.1 h.2 hp
  rcases le_total i j with hij|hji
  · rw [add_comm (a*10^i)] at hp ⊢
    exact top hA hd hq hK hm hb hb' ha ha' hc hc' hj hij (by omega) hp
  exact top hA hd hq hK hm ha ha' hb hb' hc hc' hi hji (by omega) hp

end DecimalFixedPoint.SparseDigits

