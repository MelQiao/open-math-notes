import LowLast

/-! # A quadratic bound with no exceptional discriminants for negative offsets -/

namespace DecimalFixedPoint.LowLast

open OeisA67599

variable {M A p q u b c K R L i : ℕ}

private theorem finish (hL : 0<L) (hb : b ≤ L) (hc : c ≤ L)
    (hu : u ≤ L) (hbp : 0<b) (hcp : 0<c) (hK : 0<K)
    (hk : K*10^i ≤ b*M+c)
    (he : residue M b c u K + 100*b*c*M*A*R = (u*M-100*c)*K*(10^i*R)) :
    10^i*R ≤ (M+32)^2*L^3 := by
  obtain ⟨h₁,h₂⟩ := bounds hL hb hc hu hK (by positivity) hk
  have hd (z : ℕ) (hz : z ∣ 100) (hz' : z ∣ 10^i) : z*R ≤ residue M b c u K := by
    have hd' := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left hz b) c) M) A
    apply Nat.le_of_dvd (residue_pos hbp hcp)
    apply (Nat.dvd_add_iff_left (Nat.mul_dvd_mul hd' (dvd_refl R))).mpr
    rw [he]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hz' (dvd_refl R)) _
  rcases le_total i 2 with h|h
  · exact (hd (10^i) (pow_dvd_pow 10 h) (dvd_refl _)).trans
      (h₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by decide))))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<100)
  rw [mul_left_comm 100]
  exact (Nat.mul_le_mul_left (10^i) (hd 100 (dvd_refl _) (pow_dvd_pow 10 h))).trans
    (by rw [← mul_assoc]; exact h₂)

theorem quadratic (hm : 2≤M*p) (hq : q.Prime) (hpq : p<q)
    (hmax : ∀ r ∈ (M*p).primeFactors, r < q) (h₀ : a (M*p)=(A*shift p+p)*10+1)
    (ha : a (M*p*q)=M*p*q)
    (hbp : 0<b) (hcp : 0<c) (hb : b ≤ L) (hc : c ≤ L) (hu : u ≤ L)
    (hw : c*q+b=u*shift q) :
    shift q ≤ (M+32)^2*L^3 := by
  obtain ⟨K,hK,h₁,h₂,_⟩ := offset hm hq hmax ha hcp hw
  have h₃ := (append_prime hm hq hmax).symm.trans ha
  rw [h₀] at h₂ h₃
  have he : M*p*q=((A*shift p+p)*10+1)*shift q*10+q*10+1 := by
    rw [← h₃,add_mul]
  have hh := identity h₁ h₂ hw (lower he (shift_pos q) hw)
  have hl : (Nat.digits 10 p).length ≤ (Nat.digits 10 q).length :=
    (Nat.digits_length_le_iff (b:=10) (by decide) p).mpr (hpq.trans (lt_shift q))
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hl
  have hs : shift q=10^i*shift p := by
    rw [shift,hi,add_comm,pow_add,shift]
  rw [hs] at h₁ hh ⊢
  exact finish (hbp.trans_le hb) hb hc hu hbp hcp hK
    (scaled (shift_pos p) (lt_shift p) h₁) hh

end DecimalFixedPoint.LowLast
