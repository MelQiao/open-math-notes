import NormGate
import NormAssign

/-! # Digit bounds when the denominator is coprime to the prefix -/

namespace DecimalFixedPoint.NormWheel

open DecimalFixedPoint.Affine OeisA67599

variable {M A x y i r q c u L : ℕ} {b : ℤ}

def Exception (i : ℕ) : Prop :=
  modulus ≤ i/2+2 ∧ (i/2+2)%modulus ≤ 4 ∧
    ∃ b c X : ℕ, 0<b ∧ 0<c ∧ b*c ≤ 100 ∧ Matches b c (i/2+2) X

theorem exception_of_dvd (hg : Good M) (hm : 2200<M) (hl : 100*A<M)
    (hx : 0 < x) (hy : 0 < y)
    (hs : x+y=10^(i%2)*10^(i/2)*(M+100)) (hp : x*y=10^(i%2)*M^2*A)
    (hd : M^2 ∣ x) : Exception i := by
  obtain ⟨hgap,hres⟩ := forced_gap hg hm hl hx hy hs hp hd
  obtain ⟨_,a,c,X,ha,hc,hac,_,he⟩ := single_root hg hm hl hx hy hs hp hd
  exact ⟨hgap,hres,a,c,X,ha,hc,hac,he⟩

variable (hm : 2 ≤ M) (hr : r.Prime) (hq : q.Prime) (hrq : r < q)
    (hb : ∀ p ∈ M.primeFactors, p < r) (ha : a (M*r*q)=M*r*q)
    (ht : (Nat.digits 10 q).length=i+(Nat.digits 10 r).length)

include hm hr hq hrq hb ha ht

theorem last_denominator (hc : M.Coprime c)
    (h : (c:ℤ)*q=(u:ℤ)*shift q+b) (hu : 0<u) (hu' : u ≤ L) (hb' : b.natAbs ≤ L) :
    shift r ≤ 20*(M*L)^2 ∨ Exception i := by
  by_cases hl : shift r ≤ 20*(M*L)^2
  · exact .inl hl
  have hd : M*q-100*shift q ∣ M+10*shift q*(10*M*a M*shift r+(M+100)) := by
    refine ⟨M*r-10,?_⟩
    rw [mul_comm (M*q-100*shift q),(Triple.two_last_iff hm hr hq hrq hb).mp ha,
      Triple.target]
    ring
  obtain ⟨hg,hA,lo,_⟩ := last_two_info hm hr hq hrq hb ha
  have hq' : shift q=10^i*shift r := by unfold shift; rw [ht,pow_add]
  obtain ⟨U,hU,hU',hz⟩ := last_remainder_at (by omega) lo hg hr.pos hrq hd hq'
    h hu hu' hb' (lt_of_not_ge hl)
  have he : evalAt M (a M) 1 i 0 (10^i*U) (-(M:ℤ)*b)=0 := by
    rw [last_eval,hz,mul_zero]
  obtain ⟨x,y,hx,hy,hs,hp,he'⟩ := assigned (by omega) (by omega) (by positivity) he
  have hd' := assign_last hg hc (by omega) hU' he' hp
  rw [add_comm x] at hs
  rw [mul_comm x] at hp
  exact .inr (exception_of_dvd hg (by omega) (by omega) hy hx hs hp hd')

theorem before_denominator (hc : M.Coprime c)
    (h : (c:ℤ)*r=(u:ℤ)*shift r+b) (hu : 0<u)
    (hu' : u ≤ L) (hb' : b.natAbs ≤ L) (hc' : c ≤ L) :
    shift r < 11*10^i*((M+10)*L)^2 ∨ Exception i := by
  obtain ⟨hg,hA,lo,_,hco,hd⟩ := last_two_info hm hr hq hrq hb ha
  by_cases he : evalAt M (a M) 1 i 0 (M*u) (10*(c:ℤ)-M*b)=0
  · obtain ⟨x,y,hx,hy,hs,hp,he'⟩ := assigned (by omega) (by omega) (by positivity) he
    exact .inr (exception_of_dvd hg (by omega) (by omega) hx hy hs hp (assign_before hg hc he'))
  have hq' : 10^0*shift q=10^i*shift r^1 := by
    unfold shift
    rw [pow_zero,one_mul,pow_one,ht,pow_add]
  left
  simpa only [Nat.max_zero] using
    sharper (by omega) lo hr.pos hco hd hq' h hu hu' hb' hc' he

end DecimalFixedPoint.NormWheel
