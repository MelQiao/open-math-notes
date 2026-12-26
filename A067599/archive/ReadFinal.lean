import ReadBlock
import PowerCross

/-! # Every prime occurs before an exponent. The last place needs separate treatment. -/

namespace DecimalFixedPoint.ReadBack

open OeisA67599 Progression PowerOrder

variable {m n p A B D Q Y S k w l : ℕ}

theorem prime_before (hn : 2≤n) (hp : p ∈ n.primeFactors) :
    ∃ Y x S, 0<x ∧ S<10^x ∧ a n=(Y*shift p+p)*10^x+S := by
  have h := Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp
  obtain ⟨left,right,he⟩ := List.append_of_mem (List.mem_dedup.mpr h)
  let e := n.primeFactorsList.count p
  let blocks := fun q => [q,n.primeFactorsList.count q]
  let Y := (left.flatMap blocks).foldl concatenateNats 0
  have h₀ : 0<e := List.count_pos_iff.mpr h
  have hd : 0<(Nat.digits 10 e).length :=
    (Nat.lt_digits_length_iff (b:=10) (by decide) e).mpr (by rw [pow_zero];omega)
  obtain ⟨x,S,hS,hs⟩ := suffix_digits (right.flatMap blocks)
    (concatenateNats (concatenateNats Y p) e)
  refine ⟨Y,(Nat.digits 10 e).length+x,e*10^x+S,by omega,?_,?_⟩
  · have hh := Nat.mul_le_mul_right (10^x) (show e+1 ≤ shift e from lt_shift e)
    rw [add_mul,one_mul,shift] at hh
    rw [pow_add]
    omega
  simp only [a,if_neg (not_lt.mpr hn),he,List.flatMap_append,List.flatMap_cons,List.foldl_append,
    List.cons_append,List.nil_append,List.foldl_cons]
  change (right.flatMap blocks).foldl concatenateNats (concatenateNats (concatenateNats Y p) e) = _
  rw [hs,concatenateNats,concatenateNats,shift,pow_add]
  ring

theorem terminal_code (hm : m=B+10) (hb : 10<B)
    (hn : m*Q=(Y*10^k+p)*10+S) (hs : S<10) (he : B*Q=A*10^D+1)
    (hp : 1<p) (hp' : p<10^k) (hk : k<D) :
    ∃ C, 0<C ∧ C≤B ∧ B*p=C*10^k+1 := by
  have h₁ := digit_one hm he (by omega : 0<D)
  rw [hn,Nat.ModEq,mul_comm _ 10,Nat.mul_add_mod,Nat.mod_eq_of_lt hs,
    Nat.mod_eq_of_lt (by decide)] at h₁
  rw [h₁] at hn
  have ht : B*p*10+B*Y*10^(k+1) = m*A*10^D+10 := by
    have h : B*((Y*10^k+p)*10+1) = m*(A*10^D+1) := by
      rw [←hn,←he];ring
    rw [pow_succ]
    linear_combination h + hm
  have hg : 1 < B*p := (show 1<B by omega).trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have hy : 10^k ∣ B*p-1 := by
    apply (Nat.mul_dvd_mul_iff_right (by decide : 0<10)).mp
    rw [←pow_succ,Nat.sub_mul,one_mul]
    have hz : 10^(k+1) ∣ m*A*10^D := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 10 hk) _
    obtain ⟨t,ht'⟩ := hz
    have h : B*p*10-10 + B*Y*10^(k+1) = 10^(k+1)*t := by omega
    exact (Nat.dvd_add_iff_left (dvd_mul_left (10^(k+1)) (B*Y))).mpr (by rw [h];exact dvd_mul_right _ _)
  obtain ⟨C,hC⟩ := hy
  have hh : B*p=C*10^k+1 := by rw [mul_comm C];omega
  refine ⟨C,?_,?_,hh⟩
  · by_contra! hc
    rw [show C=0 by omega,zero_mul] at hh
    omega
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<10^k)
  have := Nat.mul_le_mul_left B hp'.le
  omega


/-- For the last position the two signs agree. Primitivity rules out the exact power. -/
theorem terminal (hm : m=B+10) (hb : 10<B) (hw : B≤10^w)
    (hn : m*Q=(Y*10^k+p)*10+S) (hs : S<10) (he : B*Q=A*10^D+1)
    (hp : 1<p) (hp' : p<10^k) (hk : k<D)
    (hp₀ : 10^(k-1)≤p) (hQ : p ∣ Q) (hne : p≠Q)
    (ha : 0<A) (ha' : A≤10^w)
    (hpow : ∀ v t : ℕ, A*10^D=v^t → t≤1) :
    k ≤ w*(D/k+1)+w+4 := by
  obtain ⟨C,hc,hc',h₁⟩ := terminal_code hm hb hn hs he hp hp' hk
  have hd : p ∣ C*10^k+1 := by rw [←h₁];exact dvd_mul_left _ _
  have hf : p ∣ A*10^D+1 := by rw [←he];exact dvd_mul_of_dvd_right hQ _
  have hp₂ : 10^(k-2)≤p := (Nat.pow_le_pow_right (by decide) (by omega : k-2≤k-1)).trans hp₀
  by_contra! h
  have hh : D<k*(D/k+1) := by
    rw [Nat.mul_succ]
    have hm₁ := Nat.mod_add_div D k
    have hm₂ := Nat.mod_lt D (by omega : 0<k)
    omega
  have eq := primitive_shift hc ha (hc'.trans hw) ha' hd hf hp₂ (by omega) hh hpow
  apply hne
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0<B)
  rw [h₁,he,eq]

end DecimalFixedPoint.ReadBack

