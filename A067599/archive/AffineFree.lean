import AffineInitial
import FourLiftSound
import Triple

/-! # No rational root for the leading prime power of a three-prime fixed point -/

namespace DecimalFixedPoint.Affine
open OeisA67599

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " /ₙ " => Nat.div

variable {p u a k r q : ℕ}

private theorem power_step (p k a M : ℕ) :
    powers p (k+1) a M =
      bif Nat.ble 10000000000 M then true else
        let A := p *ₙ Uniform.pad a +ₙ a
        (Nat.ble M (100 *ₙ A +ₙ 100) || Nat.ble (10000 *ₙ A +ₙ 1111) M ||
          initial p a M A) && powers p k (a +ₙ 1) (M *ₙ p) := rfl

private theorem power_at (hp : p.Prime) (hu : 1 ≤ u)
    (ha : a ≤ u) (hk : u < a+k)
    (lo : 100*(p*shift u+u)+100 < p^u)
    (hi : p^u ≤ 10000*(p*shift u+u)+1110) (ht : p^u < 10^10)
    (h : powers p k a (p^a)=true) : initial p u (p^u) (p*shift u+u) = true := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    have hh := (Nat.pow_le_pow_right hp.pos ha).trans_lt ht
    simp only [power_step,ble_false (show p^a<10000000000 from hh),Bool.cond_false,
      Nat.mul_eq,Nat.add_eq,Bool.and_eq_true] at h
    rcases ha.eq_or_lt with he|he
    · subst a
      have hu' : u ≤ 60 := by
        by_contra! h'
        have := (Nat.pow_le_pow_left hp.two_le 60).trans
          (Nat.pow_le_pow_right hp.pos (by omega : 60 ≤ u))
        omega
      have hc := h.1
      rw [Uniform.pad_eq hu hu',ble_false lo,ble_false (by omega :
        p^u<10000*(p*shift u+u)+1111)] at hc
      exact hc
    rw [← pow_succ] at h
    exact ih he (by omega) h.2

theorem no_root (hc : jobs.accept = true) (hp : p.Prime)
    (hg : Good p) (hu : 2 ≤ u) (hu' : u < 100) (hp' : p < 100000)
    (lo : 100*(p*shift u+u)+100 < p^u)
    (hi : p^u ≤ 10000*(p*shift u+u)+1110) (ht : p^u < 10^10) :
    Free (p^u) (p*shift u+u) := by
  have h2 := hg.1
  have h5 := hg.2
  have h3 := hp.two_le
  have h : base p=true := Four.ranges_at hc (by omega) (by omega) (by omega) hp'
  simp only [base,Four.candidate_true hp,beq_false (by omega : p≠5),
    Bool.not_false,Bool.true_and,Bool.cond_true] at h
  rw [Nat.mul_eq,← pow_two] at h
  exact free_of_initial hp (by omega : 1 ≤ u) rfl (by omega) (hg.pow u) lo
    (power_at hp (by omega) hu (by omega : u<2+98) lo hi ht h)

theorem data (hc : jobs.accept = true)
    (hp : p.Prime) (hr : r.Prime) (hq : q.Prime) (hpr : p < r) (hrq : r < q)
    (hu : 1 ≤ u) (ha : OeisA67599.a (p^u*r*q) = p^u*r*q) :
    let M := p^u
    let A := p*shift u+u
    110 ≤ M ∧ M < 10^10 ∧ 100*A+100 < M ∧ Free M A ∧
      M*r-10 ∣ M+10*shift q*(10*M*A*shift r+(M+100)) := by
  obtain ⟨hu2,hu',hp',lo,hi,ht⟩ := Triple.first_power hp hr hq hpr hrq hu ha
  have hm := hp.two_le.trans (Nat.le_self_pow (by omega : u ≠ 0) p)
  have hmax (x : ℕ) (hx : x ∈ (p^u).primeFactors) : x < r := by
    have hxp := Nat.prime_of_mem_primeFactors hx
    exact ((Nat.prime_dvd_prime_iff_eq hxp hp).mp
      (hxp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hx))).trans_lt hpr
  have hall (x : ℕ) (hx : x ∈ (p^u*r).primeFactors) : x < q := by
    have hxp := Nat.prime_of_mem_primeFactors hx
    rcases hxp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hx) with h|h
    · exact ((Nat.prime_dvd_prime_iff_eq hxp hp).mp (hxp.dvd_of_dvd_pow h)).trans_lt
        (hpr.trans hrq)
    exact ((Nat.prime_dvd_prime_iff_eq hxp hr).mp h).trans_lt hrq
  have hn := (append_prime (hm.trans (Nat.le_mul_of_pos_right _ hr.pos)) hq hall).symm.trans ha
  have hg : Good p := by
    have hd : p ∣ p^u*r*q := dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow (dvd_refl _) (by omega)) _) _
    rw [← hn] at hd
    exact ⟨fun h => by have := dvd_trans h hd;omega,fun h => by have := dvd_trans h hd;omega⟩
  have he := encode_pair hp hr hpr hu (by decide : 1≤1)
  rw [pow_one,append_prime hm hr hmax] at he
  change (OeisA67599.a (p^u)*shift r+r)*10+1=((p*shift u+u)*shift r+r)*shift 1+1 at he
  rw [shift_digit (by decide : 0<1) (by decide)] at he
  have hm' : OeisA67599.a (p^u)=p*shift u+u := by
    apply Nat.eq_of_mul_eq_mul_right (shift_pos r)
    omega
  have hT := (Triple.two_last_iff hm hr hq hrq hmax).mp ha
  rw [Triple.target,hm'] at hT
  refine ⟨by omega,ht,lo,no_root hc hp hg hu2 hu' hp' lo hi ht,?_⟩
  exact ⟨p^u*q-100*shift q,by rw [hT];ring⟩

end DecimalFixedPoint.Affine
