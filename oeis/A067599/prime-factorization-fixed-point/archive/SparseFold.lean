import SparseShapes
import SparsePlaces

/-! # A three-term multiple of a large factor of a decimal binomial -/

namespace DecimalFixedPoint.SparseDigits

variable {A D N t q a b c i j k : ℕ}

private theorem mark_mod (hd : q ∣ A*10^D+1) (x : Mark D t N) :
    (x.folded A : ZMod q) = x.value*(10:ZMod q)^t*(-(A:ZMod q))^N := by
  have hm := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hm
  have hs : (10:ZMod q)^D*(-(A:ZMod q))=1 := by
    rw [mul_comm,neg_mul,eq_neg_iff_add_eq_zero.mpr hm,neg_neg]
  have h := congrArg (fun u : ℕ => (u:ZMod q)) x.shift
  rw [pow_add,mul_comm x.n,mul_comm N, pow_mul, pow_mul] at h
  push_cast at h
  unfold Mark.folded
  push_cast
  calc
    _ = (x.small:ZMod q)*((10:ZMod q)^D)^N*(-(A:ZMod q))^x.n*(-(A:ZMod q))^N := by
      rw [show (x.small:ZMod q)*((10:ZMod q)^D)^N*(-(A:ZMod q))^x.n*(-(A:ZMod q))^N =
        (x.small:ZMod q)*(-(A:ZMod q))^x.n*((10:ZMod q)^D*(-(A:ZMod q)))^N by
          rw [mul_pow];ring,hs,one_pow,mul_one]
    _ = _ := by
      rw [← h,show (x.value:ZMod q)*((10:ZMod q)^t*((10:ZMod q)^D)^x.n)*
        (-(A:ZMod q))^x.n*(-(A:ZMod q))^N =
        (x.value:ZMod q)*10^t*(-(A:ZMod q))^N*((10:ZMod q)^D*(-(A:ZMod q)))^x.n by
          rw [mul_pow];ring,hs,one_pow,mul_one]

theorem folded_zero (hd : q ∣ A*10^D+1) (x y z : Mark D t N)
    (hp : q ∣ x.value+y.value+z.value)
    (hb : (x.folded A).natAbs + (y.folded A).natAbs + (z.folded A).natAbs < q) :
    x.folded A+y.folded A+z.folded A=0 := by
  have h : (q:ℤ) ∣ x.folded A+y.folded A+z.folded A := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_add,
      mark_mod hd x,mark_mod hd y,mark_mod hd z,
      ← add_mul,← add_mul,← add_mul,← add_mul,← Nat.cast_add,← Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).mpr hp,zero_mul,zero_mul]
  have h₀ := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_natCast] at h₀
  by_contra! hn
  have hu := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) h₀
  have h₁ := Int.natAbs_add_le (x.folded A) (y.folded A)
  have h₂ := Int.natAbs_add_le (x.folded A+y.folded A) (z.folded A)
  omega

private theorem mark_of_digit (hA : 0<A) (ht : t≤D)
    (ha : 0<a) (ha' : a<10) (hi : i+D≤D*N) (hr : (i+t)%D ≤ 2*D/3) :
    ∃ x : Mark D t N, x.value=a*10^i ∧ (x.folded A).natAbs ≤ 9*10^(2*D/3)*A^N := by
  let n := N-(i+t)/D
  have h₁ : (i+t)/D ≤ N := Nat.div_le_of_le_mul (by omega)
  have h₂ : i+t+n*D=(i+t)%D+N*D := by
    have h := Nat.mod_add_div (i+t) D
    have h' := Nat.mul_le_mul_left D h₁
    unfold n
    rw [mul_comm _ D,Nat.mul_sub,mul_comm N D]
    omega
  let x : Mark D t N := ⟨a,i,(i+t)%D,n,ha,ha',h₂⟩
  refine ⟨x,rfl,?_⟩
  unfold Mark.folded
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_natCast]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega : a≤9)
    (Nat.pow_le_pow_right (by decide) hr)) (Nat.pow_le_pow_right hA (Nat.sub_le _ _))

theorem trinomial (hA : A=37 ∨ A=74) (hD : 0<D) (hd : q ∣ A*10^D+1)
    (hq : 27*10^(2*D/3)*A^N < q)
    (ha : 0<a) (ha' : a<10) (hb : 0<b) (hb' : b<10) (hc : 0<c) (hc' : c<10)
    (hi : i+D≤D*N) (hj : j+D≤D*N) (hk : k+D≤D*N)
    (hp : q ∣ a*10^i+b*10^j+c*10^k) :
    canonical A D (a*10^i+b*10^j+c*10^k) := by
  have ha₀ : 0<A := by omega
  obtain ⟨t,ht,hr,hs,hu⟩ := rotate hD i j k
  obtain ⟨x,hx,hx'⟩ := mark_of_digit ha₀ ht ha ha' hi hr
  obtain ⟨y,hy,hy'⟩ := mark_of_digit ha₀ ht hb hb' hj hs
  obtain ⟨z,hz,hz'⟩ := mark_of_digit ha₀ ht hc hc' hk hu
  rw [←hx,←hy,←hz] at hp ⊢
  apply shape hA x y z (folded_zero hd x y z hp _)
  have h₀ : 9*10^(2*D/3)*A^N + 9*10^(2*D/3)*A^N + 9*10^(2*D/3)*A^N =
      27*10^(2*D/3)*A^N := by ring
  omega

end DecimalFixedPoint.SparseDigits
