import ReadBlock
import GapSupport

/-! # How long can a nonfinal prime inside a decimal binomial be? -/

namespace DecimalFixedPoint.Clear

open OeisA67599 Progression ReadBack

variable {n m q p b D L K G t i : ℕ}

theorem size (hb : 0 < b) (hk : 0 < K) (hk' : K < 10^L) (hg : G < 10^L)
    (hd : L ≤ D) (he : b*n = K*10^D+G) : 10^D ≤ b*n ∧ n < 10^(D+L) := by
  have h₁ := Nat.mul_le_mul_right (10^D) (show K+1 ≤ 10^L by omega)
  have h₂ := Nat.mul_le_mul_right (10^D) (show 1 ≤ K by omega)
  have h₃ := Nat.pow_le_pow_right (by decide : 0 < 10) hd
  have h₄ := Nat.le_mul_of_pos_left n hb
  rw [add_mul,one_mul,←pow_add,add_comm L D] at h₁
  rw [one_mul] at h₂
  omega

theorem earlier (hm : 2 ≤ m) (hq : q.Prime) (hmax : ∀ p ∈ m.primeFactors, p < q)
    (ha : a (m*q) = m*q) (hb : 0 < b) (hb' : b < 10^L) (hk : 0 < K) (hk' : K < 10^L)
    (hg : G < 10^L) (hd : L ≤ D) (he : b*(m*q) = K*10^D+G) (hp : p ∈ m.primeFactors) :
    let k := (Nat.digits 10 p).length
    k*k ≤ (4*L+2)*k+4*L*D := by
  let k := (Nat.digits 10 p).length
  have h₀ := (Nat.prime_of_mem_primeFactors hp).pos
  have hkp : 0 < k :=
    (Nat.lt_digits_length_iff (b:=10) (by decide) p).mpr (by rw [pow_zero];omega)
  have h₁ : 10^(k-1) ≤ p := (Nat.lt_digits_length_iff (b:=10) (by decide) p).mp
    (by change k-1 < k;omega)
  have h₂ : p < 10^k := lt_shift p
  by_cases h : k ≤ L
  · exact (Nat.mul_le_mul_right k (by omega : k ≤ 4*L+2)).trans (Nat.le_add_right _ _)
  have h₃ := Nat.pow_le_pow_right (by decide : 0 < 10) (show L ≤ k-1 by omega)
  obtain ⟨Y,x,S,hs,hu⟩ := prime_position hm hp
  let d := (Nat.digits 10 q).length
  let T := (S*10^d+q)*10+1
  have ht : T < 10^(x+d+1) := by
    have hq₁ : q < 10^d := lt_shift q
    have hh := Nat.mul_le_mul_right (10^d) (show S+1 ≤ 10^x by omega)
    rw [add_mul,one_mul] at hh
    rw [pow_succ,pow_add]
    unfold T
    omega
  have ht' : G < b*T := by
    have hv := Nat.le_mul_of_pos_left T hb
    have hh := hmax p hp
    unfold T at *
    omega
  have hw : m*q = (Y*10^k+p)*10^(x+d+1)+T := by
    calc
      _ = (a m*shift q+q)*10+1 := ha.symm.trans (append_prime hm hq hmax)
      _ = _ := by
        rw [hu,pow_succ,pow_add]
        unfold T d k shift
        ring
  have hi : k+(x+d+1) ≤ D+L := by
    have hsize := (size hb hk hk' hg hd he).2
    have hs' : 10^(k-1+(x+d+1)) < 10^(D+L) := by
      rw [pow_add]
      apply lt_of_le_of_lt _ hsize
      rw [hw]
      exact (Nat.mul_le_mul_right _ (h₁.trans (Nat.le_add_left _ _))).trans (Nat.le_add_right _ _)
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hs'
    omega
  have hdiv : 10^k*10^(x+d+1) ∣ b*10^L*(m*q)-G*10^L := by
    rw [mul_right_comm b,he,add_mul,Nat.add_sub_cancel,mul_assoc,←pow_add,←pow_add]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 10 hi) _
  have hv : G*10^L < b*10^L*T := by
    rw [mul_right_comm b]
    exact Nat.mul_lt_mul_of_pos_right ht' (by positivity)
  obtain ⟨U,V,_,hU,hV₀,hV,hUV⟩ := block hw ht h₂ hv hdiv
  have hmod : U*10^k ≡ V [MOD p] := by
    rw [←hUV,Nat.ModEq,mul_comm _ p,Nat.mul_add_mod]
  have hdvd : p ∣ K*10^D+G := by
    rw [←he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) _) _
  have hw' : b*10^L ≤ 10^(2*L) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul_right _ hb'.le
  have hr := ReadBack.length hk'.le hk hg.le (hU.trans hw') hV₀ (hV.trans hw') h₁ hdvd hmod hkp
  change k*k ≤ _
  rwa [show 4*L+2 = 2*L+2*L+2 by omega,show 4*L = 2*(2*L) by omega]

end DecimalFixedPoint.Clear
