import FourSide
import FourSquare

/-! # Soundness of both linear tests -/

namespace DecimalFixedPoint.Four
open DecimalFixedPoint.Uniform

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " /ₙ " => Nat.div

variable {q x y X Q F P e u k a : ℕ}

private theorem possible_true (hp : x.Prime) : possible x = true := by
  by_cases h : x ≤ 31
  · have hh : ∀ z : Fin 32, Tri.primeTest z.val = true → possible z.val = true := by
      decide +kernel
    exact hh ⟨x,by omega⟩ (candidate_small hp h)
  simp only [possible,Bool.cond_eq_ite,Nat.ble_eq,if_neg h,Nat.beq_eq]
  rw [show 8222838654177922817725562880000000 = Nat.factorial 31 by decide +kernel]
  exact (hp.coprime_iff_not_dvd.mpr (fun hd => h (hp.dvd_factorial.mp hd))).gcd_eq_one
where
  candidate_small {p : ℕ} (hp : p.Prime) (h : p ≤ 31) : Tri.primeTest p = true :=
    Tri.primeTest_iff.mpr ⟨hp,by omega⟩

theorem linear_false {K L B : ℕ} (hy : y.Prime) (hy' : y < 10000000)
    (hb : 0 < B) (he : P*y = K*y+(L*shift y+B)) : linear P K L B (shift y) = false := by
  have hz : 0 < L*shift y+B := by omega
  have hh : K < P := Nat.lt_of_mul_lt_mul_right (show K*y < P*y by omega)
  have hm : L*shift y+B=(P-K)*y := by rw [Nat.sub_mul,he,Nat.add_sub_cancel_left]
  simp only [linear,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,rawMod,rawDiv,hm,
    Nat.mul_mod_right,Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hh),
    possible_true hy,scale_eq hy.pos hy',Nat.beq_refl]
  rfl

private theorem exps_step (A x X q Q k a P : ℕ) :
    exps A x X q Q (k+1) a P =
      let H := 1000 *ₙ (A +ₙ 1) *ₙ X *ₙ Q
      bif Nat.ble (H *ₙ 100) P then true else
        let E := pad a
        (Nat.ble (H *ₙ E) P || sides A P x X a E q Q) &&
          exps A x X q Q k (a +ₙ 1) (P *ₙ x) := rfl

private theorem exps_false {M A : ℕ} (hx : 2 ≤ x) (he : e ≤ 28)
    (ha : 2 ≤ a) (ha' : a ≤ e) (hk : e < a+k)
    (hb : M*x^e*F < 1000*(A+1)*X*Q*shift e)
    (hf : sides A (M*x^e*F) x X e (shift e) q Q = false) :
    exps A x X q Q k a (M*x^a*F) = false := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    have ht : M*x^a*F < 1000*(A+1)*X*Q*100 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by omega : 0 < x) ha')))
        (hb.trans_le (Nat.mul_le_mul_left _ (shift_le_hundred (by omega))))
    simp only [exps_step,Nat.mul_eq,Nat.add_eq,Bool.cond_eq_ite,Nat.ble_eq,if_neg ht.not_ge]
    rcases ha'.eq_or_lt with h | h
    · subst a
      have hh : Nat.ble (1000*(A+1)*X*Q*shift e) (M*x^e*F) = false :=
        Bool.eq_false_iff.mpr (fun h => hb.not_ge (Nat.ble_eq.mp h))
      rw [pad_eq (by omega) (by omega),hh,hf]
      rfl
    rw [show M*x^a*F*x=M*x^(a+1)*F by ring,ih (by omega) h (by omega),Bool.and_false]

private theorem leading_step (x X q Q k a P : ℕ) :
    leading x X q Q (k+1) a P =
      bif Nat.ble (3000000 *ₙ X *ₙ Q) P then true else
        let A := 2 *ₙ pad a +ₙ a
        (Nat.ble (10000 *ₙ (A +ₙ 1) *ₙ X *ₙ Q) P ||
          exps A x X q Q 30 2 P) && leading x X q Q k (a +ₙ 1) (P *ₙ 2) := rfl

private theorem leading_false (hu : 2 ≤ u) (hu' : u ≤ 28) (ha : 2 ≤ a)
    (ha' : a ≤ u) (hk : u < a+k) (hb : 2^u*x^2*F < 10000*(front u+1)*X*Q)
    (hf : exps (front u) x X q Q 30 2 (2^u*x^2*F) = false) :
    leading x X q Q k a (2^a*x^2*F) = false := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    have ht : 2^a*x^2*F < 3000000*X*Q :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) ha')))
        (hb.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left 10000 (front_bounds hu (by omega)).1))))
    simp only [leading_step,Nat.mul_eq,Nat.add_eq,Bool.cond_eq_ite,Nat.ble_eq,if_neg ht.not_ge]
    rcases ha'.eq_or_lt with h | h
    · subst a
      have hh : Nat.ble (10000*(front u+1)*X*Q) (2^u*x^2*F) = false :=
        Bool.eq_false_iff.mpr (fun h => hb.not_ge (Nat.ble_eq.mp h))
      rw [pad_eq (by omega) (by omega),← front,hh,hf]
      rfl
    rw [show 2^a*x^2*F*2=2^(a+1)*x^2*F by ring,ih (by omega) h (by omega),Bool.and_false]

private theorem across_step (q Q F k a : ℕ) :
    across q Q F (k+1) a =
      bif Nat.ble q a || Nat.ble (600000 *ₙ Q) (a *ₙ F) then true
      else across q Q F k a && across q Q F k (a +ₙ Nat.pow 2 (k+1)) := rfl

private theorem across_false (h : inside q Q F x = false) (hx : x < q)
    (hb : x*F < 600000*Q) (hlo : a ≤ x) (hhi : x < a+2^(k+1)) (he : x%2 = a%2) :
    across q Q F k a = false := by
  induction k generalizing a with
  | zero =>
    rw [show a=x by omega]
    exact h
  | succ k ih =>
    have hh := (Nat.mul_le_mul_right F hlo).trans_lt hb
    simp only [across_step,Bool.cond_eq_ite,Bool.or_eq_true,Nat.ble_eq,Nat.mul_eq,Nat.add_eq,
      Nat.pow_eq,if_neg (by omega : ¬ (q ≤ a ∨ 600000*Q ≤ a*F))]
    by_cases hc : x < a+2^(k+1)
    · rw [ih hlo hc he,Bool.false_and]
    rw [pow_succ] at hhi
    rw [ih (a := a+2^(k+1)) (by omega) (by omega) (by rw [pow_succ];omega),
      Bool.and_false]


private theorem bound_small (hx : x.Prime) (he : 2 ≤ e)
    (hb : 2^u*x^e*F < 1000*(front u+1)*X*Q*shift e) :
    2^u*x^2*F < 10000*(front u+1)*X*Q := by
  apply Nat.lt_of_mul_lt_mul_right (a := x^(e-2))
  rw [show 2^u*x^2*F*x^(e-2)=2^u*(x^(e-2)*x^2)*F by ring,← pow_add,
    Nat.sub_add_cancel he]
  refine hb.trans_le ((Nat.mul_le_mul_left _ (Weight.exp_cover (.inl rfl) hx.two_le he)).trans ?_)
  ring_nf
  exact le_rfl

private theorem side_at (hc : sideJobs.accept = true) (hq7 : 7 ≤ q) (ho : q%2=1)
    (hlt : q < 2500000) : side q = true := by
  have both {j k : Tri.Jobs} (h : (Tri.Jobs.pair j k).accept = true) :
      j.accept = true ∧ k.accept = true := by simpa only [Tri.Jobs.accept,Bool.and_eq_true] using h
  obtain ⟨h1,h2⟩ := both hc
  obtain ⟨h2,h3⟩ := both h2
  by_cases h : q < 10000
  · exact ranges_at h1 hq7 (by omega) ho h
  by_cases h' : q < 100000
  · exact ranges_at h2 (by omega) (by omega) ho h'
  exact ranges_at h3 (by omega) (by omega) ho hlt

theorem exclude_side (hc : sideJobs.accept = true)
    (hx : x.Prime) (hq : q.Prime) (hx2 : 2 < x) (hxq : x < q) (hq7 : 7 ≤ q)
    (hu : 2 ≤ u) (hu' : u ≤ 28) (he : 2 ≤ e) (he' : e ≤ 28)
    (hb : 2^u*x^e*(q*q) < 1000*(front u+1)*shift x*shift q*shift e)
    (hf : q < 2500000 → sides (front u) (2^u*x^e*(q*q)) x (shift x) e (shift e) q (shift q) = false) :
    False := by
  have hs := bound_small hx he hb
  have hm : x^2*(q*q) < 60000*shift x*shift q := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^u)
    rw [← mul_assoc]
    refine hs.trans_le ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (front_bounds hu (by omega)).2))).trans ?_)
    ring_nf
    exact le_rfl
  have ht : x*(q*q) < 600000*shift q := by
    apply Nat.lt_of_mul_lt_mul_left (a := x)
    rw [← mul_assoc,← sq]
    refine hm.trans_le ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (shift_le hx.pos))).trans ?_)
    ring_nf
    exact le_rfl
  have hQ : q*q < 200000*shift q := by
    have := (Nat.mul_le_mul_right (q*q) hx2).trans_lt ht
    omega
  have hq' : q < 2500000 := by
    by_contra! h'
    have := Nat.mul_le_mul_right q h'
    have := shift_le hq.pos
    omega
  have hx' : x < 4099 := by
    have ha : x*q < 6000000 := by
      apply Nat.lt_of_mul_lt_mul_right (a := q)
      rw [mul_assoc]
      exact ht.trans_le ((Nat.mul_le_mul_left _ (shift_le hq.pos)).trans (by ring_nf;exact le_rfl))
    by_contra! h'
    have := Nat.mul_le_mul h' (h'.trans hxq.le)
    omega
  have hh := exps_false hx.two_le he' (a:=2) le_rfl he (by omega : e < 2+30) hb (hf hq')
  have hl := leading_false hu hu' (a:=2) le_rfl hu (by omega : u < 2+30) hs hh
  have hi : inside q (shift q) (q*q) x = false := by
    simp only [inside,possible_true hx,Bool.cond_true,scale_eq hx.pos (by omega),
      Nat.mul_eq,← sq]
    rw [show 4*(x^2*q^2) = 2^2*x^2*(q*q) by ring,hl,Bool.or_false]
    exact Bool.eq_false_iff.mpr (fun h => hm.not_ge (by rw [← sq];exact Nat.ble_eq.mp h))
  have hno := across_false hi hxq ht (a:=3) (k:=11) hx2 hx' (odd_prime hx hx2)
  have hyes := side_at hc hq7 (odd_prime hq (by omega)) hq'
  simp only [side,candidate_true hq,Bool.cond_true,scale_eq hq.pos (by omega),
    Nat.mul_eq,hno,Bool.or_false] at hyes
  exact hQ.not_ge (Nat.ble_eq.mp hyes)


theorem first_side {A : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hxy : x < y) (hyq : y < q) (hq : q < 2500000)
    (he : P*y = 100*shift q*y+
      ((((A*shift x+x)*shift e+e)*(100*shift q))*shift y+(10*shift q+(10*q+2)))) :
    sides A P x (shift x) e (shift e) q (shift q) = false := by
  have hm : shift y*1 ≤ shift q := by
    rw [mul_one]
    exact Nat.pow_le_pow_right (by decide) (shift_mono hyq.le)
  have h := widths_false hxy.le (by omega) hm
    (linear_false hy (by omega) (by omega) he) hx.pos
  simp only [sides,Nat.add_eq,Nat.mul_eq,h,Bool.false_and]

theorem last_side {A : ℕ} (hy : y.Prime) (hyx : y < x) (hxq : x < q)
    (hq : q < 2500000)
    (he : P*y = 100*shift q*shift x*shift e*y+
      (A*(100*shift q*shift x*shift e)*shift y+
        (((shift x+x)*shift e+e)*(10*shift q)+(10*q+2)))) :
    sides A P x (shift x) e (shift e) q (shift q) = false := by
  have hm : shift y*1 ≤ shift x := by
    rw [mul_one]
    exact Nat.pow_le_pow_right (by decide) (shift_mono hyx.le)
  have h := widths_false (show 1 ≤ y from hy.pos) (by omega) hm
    (linear_false hy (by omega) (by omega) he) (by decide)
  rw [shift_digit (by decide : 0 < 1) (by decide)] at h
  simp only [sides,Nat.add_eq,Nat.mul_eq,h,Bool.and_false]

end DecimalFixedPoint.Four
