import LowDigits
import TileRecover

/-! # Repeating a digit block whose continuation is above the actual suffix -/

namespace DecimalFixedPoint.LowLast

open OeisA67599 DecimalFixedPoint.Affine

variable {M p q v e f P W t i l S : ℕ}

theorem telescope (P W t : ℕ) :
    (10^f-1)*copies P W f t+W=(P*(10^f-1)+W)*10^(f*t) := by
  induction t with
  | zero => rw [copies,mul_zero,pow_zero,mul_one,mul_comm]
  | succ t ih =>
    have hv := Nat.sub_add_cancel (Nat.one_le_pow f 10 (by decide))
    rw [copies,Nat.mul_succ f t,pow_add,← mul_assoc,← ih]
    linear_combination W*hv

theorem decimal (P W t l S : ℕ) :
    (10^f-1)*(copies P W f t*10^l+S)+W*10^l=
      (P*(10^f-1)+W)*10^(f*t+l)+(10^f-1)*S := by
  rw [pow_add]
  linear_combination (10^l)*telescope (f:=f) P W t

theorem recover_period (hm : 2 ≤ M) (hq : q.Prime)
    (hmax : ∀ p ∈ M.primeFactors, p < q) (ha : a (M*q)=M*q)
    (hf : 0<f) (he : M*q=copies P W f t*10^l+S)
    (h₁ : (10^f-1)*M+(M-10)*W*10^l < min (10^(f*t+l)) (shift q))
    (h₂ : (M-10)*(10^f-1)*S < min (10^(f*t+l)) (shift q)) :
    10^f-1=(M-10)*Nat.gcd W (10^f-1) ∧ Progression.period M ∣ f := by
  have hd := decimal (f:=f) P W t l S
  rw [← he] at hd
  exact Tiles.recover hm hq hmax ha hd (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)))
    hf h₁ h₂

theorem short (hm : 1≤M) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hv : 1≤v) (he : 1≤e) (hmax : ∀ z ∈ M.primeFactors, z < p)
    (ha : a (M*p^v*q^e)=M*p^v*q^e) (hf : 0<f) (hP : P<10^i) (hW : W<10^f)
    (hs : (10^f-1)*S < W*10^l)
    (h₁ : q=copies P W f t*10^l+S) (h₂ : (Nat.digits 10 q).length=i+f*t+l) :
    (Nat.digits 10 q).length ≤
      min (162+2*(Nat.digits 10 M).length) (20+3*(Nat.digits 10 M).length)+3*(i+f+l) := by
  let V := 10^f-1
  let b := W*10^l-V*S
  let c := 10^i*V
  let u := P*V+W
  have hv' : 0<V := Nat.sub_pos_of_lt (Nat.one_lt_pow hf.ne' (by decide))
  have hbp : 0<10^i*b := Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt hs)
  have hcp : 0<c := Nat.mul_pos (by positivity) hv'
  have hb : 10^i*b ≤ 10^(i+f+l) := by
    rw [add_assoc i,pow_add,pow_add]
    exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ hW.le))
  have ht : 10^i*10^f ≤ 9*10^(i+f+l) := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have hc : c ≤ 9*10^(i+f+l) :=
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans ht
  have hu : u ≤ 9*10^(i+f+l) := by
    apply le_trans _ ht
    refine le_trans ?_ (Nat.mul_le_mul_right (10^f) hP)
    rw [Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hW.le
  apply digits hm hp hq hpq hv he hmax ha hbp hcp hb hc hu
  have h := decimal (f:=f) P W t l S
  rw [← h₁] at h
  have hz : b+V*S=W*10^l := Nat.sub_add_cancel hs.le
  rw [shift,h₂,add_assoc i,pow_add 10 i]
  unfold u c
  unfold V at hz
  linear_combination (10^i)*h+(10^i)*hz

end DecimalFixedPoint.LowLast
