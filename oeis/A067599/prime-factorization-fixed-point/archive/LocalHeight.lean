import SharperHeight
import AffineBlocks
import BalanceCode

/-! # A digit bound for arbitrary prefixes and two final primes of exponent one -/

namespace DecimalFixedPoint.Affine

open OeisA67599

variable {M r q d i j u v L n P W s f t ℓ : ℕ} {b : ℤ}

theorem last_two_info (hm : 2 ≤ M) (hr : r.Prime) (hq : q.Prime)
    (hrq : r < q) (hb : ∀ p ∈ M.primeFactors, p < r) (ha : a (M*r*q)=M*r*q) :
    Good M ∧ 21 ≤ a M ∧ 100*a M+100 < M ∧ M ≤ 10000*a M+1110 ∧
    M.Coprime (M*r-10) ∧ M*r-10 ∣ M+10*shift q*(10*M*a M*shift r+(M+100)) := by
  have hmax (x : ℕ) (hx : x ∈ (M*r).primeFactors) : x < q := by
    have hx' := Nat.prime_of_mem_primeFactors hx
    rcases hx'.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hx) with h|h
    · exact lt_trans (hb x (Nat.mem_primeFactors.mpr ⟨hx',h,by omega⟩)) hrq
    exact ((Nat.prime_dvd_prime_iff_eq hx' hr).mp h).trans_lt hrq
  have hmr := hm.trans (Nat.le_mul_of_pos_right M hr.pos)
  have he := (last_prime_iff hmr hq hmax).mp ha
  have h := prefix_range hq he
  rw [append_prime hm hr hb] at h
  have lo : 100*a M+100<M := by
    apply Nat.lt_of_mul_lt_mul_right (a:=r)
    have := Nat.mul_le_mul_left (a M) (lt_shift r).le
    rw [add_mul,mul_assoc]
    omega
  have hi : M ≤ 10000*a M+1110 := by
    apply Nat.le_of_mul_le_mul_right _ hr.pos
    have ht := Nat.mul_le_mul_left (a M) (shift_le hr.pos)
    have hr' := hr.pos
    rw [mul_left_comm] at ht
    rw [add_mul,mul_assoc]
    omega
  have hg : Good M := by
    have hd : M ∣ M*r*q := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rw [← ha,append_prime hmr hq hmax] at hd
    exact ⟨fun h => by have := dvd_trans h hd;omega,fun h => by have := dvd_trans h hd;omega⟩
  have hc : M.Coprime (M*r-10) := by
    apply Nat.coprime_of_dvd'
    intro p _ hp hd
    have hx : 10 ≤ M*r := by omega
    have ht : p ∣ 10 := by
      have h' := Nat.dvd_sub (dvd_mul_of_dvd_left hp r) hd
      rwa [Nat.sub_sub_self hx] at h'
    have hq' := dvd_mul_of_dvd_left hd q
    rw [he] at hq'
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      ht (a (M*r))) (shift q))).mpr hq'
  have hT := (Triple.two_last_iff hm hr hq hrq hb).mp ha
  refine ⟨hg,DecimalFixedPoint.Balance.code_lower hm,lo,hi,hc,M*q-100*shift q,?_⟩
  rw [hT,Triple.target]
  ring

variable (hm : 2 ≤ M) (hr : r.Prime) (hq : q.Prime) (hrq : r < q)
    (hb : ∀ p ∈ M.primeFactors, p < r) (ha : a (M*r*q)=M*r*q)
include hm hr hq hrq hb ha

theorem digit_bound (hd : 1≤d)
    (ht : j+(Nat.digits 10 q).length=i+(Nat.digits 10 r).length*d)
    (hn : Free M (a M) ∨ ¬Pass (a M) d i j)
    (h : (v:ℤ)*r=(u:ℤ)*shift r+b) (hu : 0<u)
    (hu' : u ≤ L) (hb' : b.natAbs ≤ L) (hv' : v ≤ L) :
    shift r < 11*10^(max i j)*((M+10)*L)^(d+1) := by
  obtain ⟨hg,hA,lo,_,hc,hb⟩ := last_two_info hm hr hq hrq hb ha
  refine sharper (by omega) lo hr.pos hc hb ?_ h hu hu' hb' hv' ?_
  · unfold shift
    rw [← pow_mul,← pow_add,← pow_add,ht]
  rcases hn with hf|hf
  · exact nonzero hf (by omega) hd (by positivity)
  exact fun he => hf (pass_of_zero hg (by omega) (by omega) (by positivity) hd he)

theorem word_bound (hd : 1≤d)
    (ht : j+(Nat.digits 10 q).length=i+(Nat.digits 10 r).length*d)
    (hn : Free M (a M) ∨ ¬Pass (a M) d i j)
    (hw : 0<f) (hp : P<10^n) (hW : W<10^f) (hs : s<10^ℓ)
    (hstart : 0<P ∨ 0<W) (he : r=copies P W f t*10^ℓ+s)
    (hlen : (Nat.digits 10 r).length=n+f*t+ℓ) :
    (Nat.digits 10 r).length ≤ max i j+
      ((Nat.digits 10 (M+10)).length+(n+f+ℓ))*(d+1)+1 := by
  obtain ⟨u,v,b,h,hu,hu',hb',hv'⟩ := description hw hp hW hs hstart he hlen
  have hh := digit_bound hm hr hq hrq hb ha hd ht hn h hu hu' hb' hv'
  have hlt : shift r <
      10^(max i j+((Nat.digits 10 (M+10)).length+(n+f+ℓ))*(d+1)+2) := by
    apply lt_of_lt_of_le hh
    calc
      _ ≤ 10^2*10^(max i j)*(shift (M+10)*10^(n+f+ℓ))^(d+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
          (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (lt_shift _).le) _)
      _ = _ := by
        unfold shift
        rw [← pow_add,← pow_add,← pow_mul,← pow_add]
        congr 1
        omega
  by_contra! hbad
  exact hlt.not_ge (Nat.pow_le_pow_right (by decide : 0<10) (by omega))

#print axioms digit_bound
#print axioms word_bound

end DecimalFixedPoint.Affine
