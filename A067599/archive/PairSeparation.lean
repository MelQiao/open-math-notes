import PowerRay
import PairOrigin

/-! # A pair's prime cannot divide any other short-prefix candidate -/

namespace DecimalFixedPoint.PowerOrder

open OeisA67599 Progression

variable {p q u v H K m d : ℕ}

theorem pair_separation_at (hp : p.Prime) (hq : q.Prime)
    (hlt : p<q) (hu : 1≤u) (hv : 1≤v) (he : a (p^u*q^v)=p^u*q^v)
    (k : ℕ) (hk : 187*k+517≤K) (hl : 10^(K+2)≤p^u*q^v)
    (hfit : fits m d) (hlo : 10*a m < m-10) (hhi : m-10≤100*a m)
    (hm : m≤10^256) (hh : H<K*(100*k)) (hf : q ∣ a m*10^H+1) :
    m=p^u ∧ H=(Nat.digits 10 q).length+1 := by
  obtain ⟨_,hD,hsize,hs,hA,hd⟩ := pair_origin hp hq hlt hu hv he (by omega) hl
  have hc : 0 < a m := by omega
  obtain ⟨j,_,hj,h₁⟩ := short_sum (L:=256) (by omega) hd (pair_coeff hA k)
    (by omega) hsize (by decide : 0<1) (by decide) hc (by omega)
    (hh.trans_le (Nat.mul_le_mul_right _ hD)) hf
  rw [one_mul] at h₁
  have ht : PowerRead.test (a (p^u)) (p^u) = true := by
    rcases hs with h|h <;> rw [h]
    · rw [show a 2187=37 by decide +kernel]
      exact PowerRead.test37
    rw [show a 2401=74 by decide +kernel]
    exact PowerRead.test74
  exact PowerRead.unique hfit hlo hhi hm hA rfl ht hj h₁

theorem no_two_at {b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p<q) (hu : 1≤u) (hv : 1≤v) (he : a (p^u*q^v)=p^u*q^v)
    (k : ℕ) (hk : 187*k+7≤K) (hl : 10^(K+2)≤p^u*q^v)
    (hc : 0<c) (hc' : c<10) (hb : 0<b) (hb' : b<10) (hh : H<K*(100*k)) :
    ¬q ∣ c*10^H+b := by
  intro hf
  obtain ⟨_,hD,hsize,_,hA,hd⟩ := pair_origin hp hq hlt hu hv he (by omega) hl
  obtain ⟨j,_,hj,h₁⟩ := short_sum (L:=1) (by omega) hd (pair_coeff hA k)
    (by omega) hsize hb (by omega) hc (by omega)
    (hh.trans_le (Nat.mul_le_mul_right _ hD)) hf
  have h₂ : 37 ∣ c*10^H := by
    rw [h₁]
    apply dvd_mul_of_dvd_right
    apply dvd_pow
    · exact dvd_mul_of_dvd_left (by omega : 37 ∣ a (p^u)) _
    · obtain ⟨i,hi⟩ := hj
      omega
  have h₃ : Nat.Prime 37 := by decide
  rcases h₃.dvd_mul.mp h₂ with h|h
  · omega
  have := h₃.dvd_of_dvd_pow h
  omega

end DecimalFixedPoint.PowerOrder
