import ReverseSlope
import ReverseBound
import PolyJoin
import BalanceCode

/-! # A height bound for prescribed final primes and signed polynomial descriptions -/

namespace DecimalFixedPoint.Reverse

open Polynomial PolyTail OeisA67599
noncomputable section

variable {m p r q d e f : ℕ} {P R : ℝ[X]} {x h U V Y α β : ℝ}

private theorem read (ho : Ordered m [p,r,q]) (hf : a (m*p*r*q)=m*p*r*q) :
    ((m:ℝ)*(p*r)-10)*q =
    (10*(shift q:ℝ))*((10*(shift r:ℝ))*(a m*(10*(shift p:ℝ))+10*p+1)+10*r+1)+1 := by
  rw [ho.tail.tail.step,ho.tail.step,ho.step] at hf
  have he := congrArg (fun n : ℕ => (n:ℝ)) hf
  push_cast at he
  linarith only [he]

/-- Exponents d, e and f describe rates of growth of place values,
not multiplicities of prime factors. -/
theorem prescribed (ho : Ordered m [p,r,q]) (hf : a (m*p*r*q)=m*p*r*q)
    (hx : 1 ≤ x) (hh : 10 ≤ h) (hs : 512*h^13 < x)
    (hd : 0 < d) (hde : d ≤ e) (hef : e ≤ f)
    (hp : P.eval x=p) (hr : R.eval x=r) (hq : α*x^f+β=q)
    (hU : U*x^d=10*(shift p:ℝ)) (hV : V*x^e=10*(shift r:ℝ))
    (hY : Y*x^f=10*(shift q:ℝ)) (hu : 0 < U) (hv : 0 < V) (hy : 0 < Y)
    (ha : 0 < α) (hpd : P.natDegree=d) (hrd : R.natDegree=e)
    (hpt : 0 < P.coeff d) (hrt : 0 < R.coeff e)
    (hm : (m:ℝ) ≤ h) (hP : Size P h) (hR : Size R h)
    (hB : Size (C (a m*U)) h) (hV' : Size (C V) h) (hY' : Size (C Y) h)
    (ha' : Size (C α) h) (hb' : Size (C β) h) :
    d=f ∧ e=f ∧ ∀ k, 0 < k → k < f → P.coeff k=0 ∧ R.coeff k=0 := by
  have he := read ho hf
  rw [← hU,← hV,← hY] at he
  have ht : ((m:ℝ)*(P.eval x*R.eval x)-10)*(α*x^f+β) =
      Y*(V*(a m*U*x^d+10*P.eval x+1)*x^e+10*R.eval x+1)*x^f+1 := by
    rw [hp,hr,hq]
    linarith only [he]
  have h₁ : 0 < (m:ℝ) := by exact_mod_cast (by have := ho.cofactor; omega : 0 < m)
  have h₂ : 0 < (a m:ℝ) := by
    have hd' := Balance.code_lower ho.cofactor
    exact_mod_cast (show 0 < a m by omega)
  have hi := identity hx hh hs hP hR (Size.nat m hm (by linarith)) hB hV' hY' ha' hb' ht
  apply equal_widths
  refine ⟨m,a m*U,V,Y,α,β,h₁,mul_pos h₂ hu,hv,hy,ha,hd,hde,hef,hpd,hrd,hpt,hrt,
    ⟨x,by linarith,?_,?_,?_⟩,hi⟩
  · rw [hp]
    exact_mod_cast (ho.primes p (by simp)).pos
  · rw [hr]
    exact_mod_cast (ho.primes r (by simp)).pos
  · rw [hq]
    exact_mod_cast (ho.primes q (by simp)).pos

#print axioms equal_widths
#print axioms prescribed

end
end DecimalFixedPoint.Reverse
