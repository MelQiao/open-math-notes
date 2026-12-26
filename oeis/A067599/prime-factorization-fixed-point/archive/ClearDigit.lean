import ClearLift
import ClearUnique

/-! # Every sufficiently long prime in a negative-offset decimal binomial gives a rational power -/

namespace DecimalFixedPoint.Clear

open OeisA67599 Progression

variable {n b D L K G p Y S x k T : ℕ}

theorem negative_block (hb' : b < 10^L)
    (hg : 0 < G) (hg' : G < 10^L) (he : b*n+G = K*10^D)
    (hn : n = (Y*10^k+p)*10^x+S) (hs : S < 10^x) (hp : p < 10^k) (hw : k+x ≤ D+L) :
    ∃ U V, 0 < V ∧ V ≤ 10^(2*L) ∧ U ≤ 10^(2*L) ∧ b*10^L*p+V = U*10^k := by
  let F := b*10^L
  have hF : F ≤ 10^(2*L) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul_right _ hb'.le
  have hg₀ : G*10^L ≤ 10^(2*L) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul_right _ hg'.le
  have hd : 10^k*10^x ∣ F*n+G*10^L := by
    unfold F
    rw [mul_right_comm b,←add_mul,he,mul_assoc,←pow_add,←pow_add]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 10 hw) _
  have he' : F*n+G*10^L = F*Y*(10^k*10^x)+(F*p*10^x+(F*S+G*10^L)) := by
    rw [hn];ring
  rw [he'] at hd
  have hd' := (Nat.dvd_add_iff_right (dvd_mul_left (10^k*10^x) (F*Y))).mpr hd
  have hv : 10^x ∣ F*S+G*10^L := (Nat.dvd_add_iff_right (dvd_mul_left _ (F*p))).mpr
    (dvd_trans (dvd_mul_left (10^x) (10^k)) hd')
  obtain ⟨V,hV⟩ := hv
  have hv₀ : 0 < V := by
    by_contra! h
    rw [show V = 0 by omega,mul_zero] at hV
    have hpos : 0 < G*10^L := by positivity
    omega
  have hx : 0 < 10^x := by positivity
  have hv₁ : V ≤ 10^(2*L) := by
    apply Nat.le_of_mul_le_mul_left _ hx
    rw [←hV,mul_comm (10^x)]
    have h₁ := Nat.mul_le_mul_right S hF
    have h₂ := Nat.mul_le_mul_left (10^(2*L)) (show S+1 ≤ 10^x by omega)
    rw [Nat.mul_succ] at h₂
    omega
  rw [hV,mul_comm _ V,←add_mul] at hd'
  obtain ⟨U,hU⟩ := hd'
  rw [mul_right_comm (10^k)] at hU
  have hU' := Nat.eq_of_mul_eq_mul_right hx hU
  rw [mul_comm _ U] at hU'
  refine ⟨U,V,hv₀,hv₁,?_,hU'⟩
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 10^k)
  rw [←hU']
  have ht := Nat.mul_le_mul_right p hF
  have hv₂ := Nat.mul_le_mul_left (10^(2*L)) (show p+1 ≤ 10^k from hp)
  rw [Nat.mul_succ] at hv₂
  omega

theorem representation (hn : 2 ≤ n) (ha : a n = n) (hL : 1 ≤ L) (hb : 0 < b) (hb' : b < 10^L)
    (hk : K < 10^L) (hg : 0 < G) (hg' : G < 10^L) (he : b*n+G = K*10^D)
    (hd : L ≤ D) (hp : p ∈ n.primeFactors) (hlen : (Nat.digits 10 p).length = k)
    (hT : D/k+1 ≤ T) (hw : 2*L+4*L*T+1 < k) :
    ∃ V u v j, Base p (b*10^L) T V u v ∧ 0 < j ∧ j ≤ T ∧ (K*10^D)*v^j = G*u^j := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have h₁ : 10^(k-1) ≤ p := (Nat.lt_digits_length_iff (b:=10) (by decide) p).mp (by omega)
  have h₂ : p < 10^k := by rw [←hlen]; exact lt_shift p
  obtain ⟨Y,x,S,hs,hu⟩ := prime_position hn hp
  rw [ha] at hu
  change n = (Y*10^(Nat.digits 10 p).length+p)*10^x+S at hu
  rw [hlen] at hu
  have hsize : n < 10^(D+L) := by
    have hv := Nat.mul_lt_mul_of_pos_right hk (by positivity : 0 < 10^D)
    rw [←pow_add,add_comm L D] at hv
    have := Nat.le_mul_of_pos_left n hb
    omega
  have hi : k+x ≤ D+L := by
    have hs' : 10^(k-1+x) < 10^(D+L) := by
      rw [pow_add]
      apply lt_of_le_of_lt _ hsize
      rw [hu]
      exact (Nat.mul_le_mul_right _ (h₁.trans (Nat.le_add_left _ _))).trans (Nat.le_add_right _ _)
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hs'
    omega
  obtain ⟨U,V,hv,hv',hU,he'⟩ := negative_block hb' hg hg' he hu hs h₂ hi
  have hmod : U*10^k ≡ V [MOD p] := by rw [←he',Nat.ModEq,mul_comm _ p,Nat.mul_add_mod]
  have hf : K*10^D ≡ G [MOD p] := by
    obtain ⟨l,hl⟩ := Nat.dvd_of_mem_primeFactors hp
    rw [←he,hl,mul_left_comm b,Nat.ModEq,Nat.mul_add_mod]
  obtain ⟨j,hj,hj',hj₀⟩ := lifted hg' hk hU hv' h₁ (by omega) (by omega) hT hw hf hmod
  have h₃ : b*10^L+1 ≤ 10^(2*L) := by
    have hv := Nat.mul_lt_mul_of_pos_right hb' (by positivity : 0 < 10^L)
    rw [two_mul,pow_add];exact hv
  have h₄ : (b*10^L+1)^T*V < p := by
    have h₅ := Nat.mul_le_mul (Nat.pow_le_pow_left h₃ T) hv'
    rw [←pow_mul,←pow_add] at h₅
    have ht₀ : 1 ≤ T := (Nat.succ_pos _).trans_le hT
    have ht₁ := Nat.le_mul_of_pos_right L ht₀
    have hh : 2*L*T+2*L < k-1 := by
      rw [mul_assoc] at hw ⊢
      omega
    exact (h₅.trans_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mpr hh)).trans_le h₁
  have hvp : V < p := (Nat.le_mul_of_pos_left V (by positivity : 0 < (b*10^L+1)^T)).trans_lt h₄
  obtain ⟨u,v,hb₀⟩ := reduced hpr hv hvp
    (h₄.trans_le ((Nat.le_mul_of_pos_left p (by positivity : 0 < b*10^L)).trans (Nat.le_add_right _ V)))
  obtain ⟨z,hz,hv₀,h₀⟩ := hb₀.form
  refine ⟨V,u,v,j,hb₀,hj,hj',?_⟩
  rw [←he',h₀,hv₀,mul_pow,mul_pow,←mul_assoc,←mul_assoc] at hj₀
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hz _) hj₀

end DecimalFixedPoint.Clear
