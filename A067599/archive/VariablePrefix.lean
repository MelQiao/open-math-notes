import CompositeCRT

/-! # A prefix with two free primes and a linear congruence for the last block -/

namespace DecimalFixedPoint.Progression

open OeisA67599

private theorem exact_width {p k : ℕ} (hk : 0 < k)
    (hl : 10^k ≤ 10*p) (hu : p < 10^k) : (Nat.digits 10 p).length = k := by
  have h1 := (Nat.digits_length_le_iff (b := 10) (k := k) (by decide) p).mpr hu
  have hlow : 10^(k-1) ≤ p := by
    have := show 10^(k-1)*10 = 10^k by rw [← pow_succ, Nat.sub_add_cancel hk]
    omega
  have := (Nat.lt_digits_length_iff (b := 10) (k := k-1) (by decide) p).mpr hlow
  omega

private theorem ranges {u l x y : ℕ} (hx : 100 ≤ x) (hy : 100 ≤ y)
    (hu : 39*y ≤ 100*u) (hv : 100*u ≤ 40*y)
    (hl : 3*x ≤ 10*l) (hr : 10*l ≤ 7*x) :
    let A := (3140*y+10*u+1)*10*x + 10*l+1
    10*A+10 < 4782969*u*l ∧ 4782969*u*l ≤ 100*A+10 := by
  intro A
  have h1 := Nat.mul_le_mul hu hl
  have h2 := Nat.mul_le_mul hv hr
  have h3 := Nat.mul_le_mul_right x hv
  have h4 := Nat.mul_le_mul_right x hy
  have ha : A = (3140*y+10*u+1)*10*x + 10*l+1 := rfl
  ring_nf at ha h1 h2 h3 h4 ⊢
  omega

theorem variable_prefix {u l s N : ℕ} (pu : u.Prime) (pl : l.Prime)
    (hs : 2 ≤ s) (hN : s < N)
    (hu : 39*10^s ≤ 100*u) (hv : 100*u ≤ 40*10^s)
    (hl : 3*10^N ≤ 10*l) (hr : 10*l ≤ 7*10^N) :
    let G := 4782969*u
    let m := G*l
    let H := G*(3140*10^s+10*u+1)*10^(N+1)+G+100
    a G = 3140*10^s+10*u+1 ∧
    a m = (3140*10^s+10*u+1)*10*10^N+10*l+1 ∧
    10*a m+10 < m ∧ m ≤ 100*a m+10 ∧
    ∀ d : ℕ, fits m d ↔ m-10 ∣ H*10^(d+1)+G := by
  intro G m H
  have hx : 100 ≤ 10^N := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 2 ≤ N)
  have hy : 100 ≤ 10^s := Nat.pow_le_pow_right (by decide : 0 < 10) hs
  have hxy := Nat.pow_le_pow_right (by decide : 0 < 10) hN
  rw [pow_succ] at hxy
  have wu := exact_width (by omega : 0 < s) (by omega : 10^s ≤ 10*u) (by omega)
  have wl := exact_width (by omega : 0 < N) (by omega : 10^N ≤ 10*l) (by omega)
  have hmax : ∀ p ∈ Nat.primeFactors 4782969, p < u := by
    intro p h
    change p ∈ Nat.primeFactors (3^14) at h
    rw [Nat.primeFactors_prime_pow (by decide) (by decide),Finset.mem_singleton] at h
    omega
  have hmax' : ∀ p ∈ Nat.primeFactors G, p < l := by
    intro p h
    rw [show G = 4782969*u from rfl,Nat.primeFactors_mul (by decide) pu.ne_zero,pu.primeFactors,
      Finset.mem_union,Finset.mem_singleton] at h
    rcases h with h|h
    · have := hmax p h
      omega
    · omega
  have he : a (3^14) = 314 := by
    rw [a,if_neg (by decide)]
    simp only [(show Nat.Prime 3 by decide).primeFactorsList_pow]
    decide
  change a 4782969 = 314 at he
  have hg : a G = 3140*10^s+10*u+1 := by
    unfold G
    rw [append_prime (by decide) pu hmax,he,shift,wu]
    ring
  have hG : 2 ≤ G := by unfold G; omega
  have ha : a m = (3140*10^s+10*u+1)*10*10^N+10*l+1 := by
    unfold m
    rw [append_prime hG pl hmax',hg,shift,wl]
    ring
  have hb : 10*a m+10 < m ∧ m ≤ 100*a m+10 := by
    rw [ha]
    exact ranges hx hy hu hv hl hr
  refine ⟨hg,ha,hb.1,hb.2,fun d => ?_⟩
  have hcop : G.Coprime 10 := by
    have hcu := pu.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 10) h
      omega)
    exact Nat.Coprime.mul_left (by decide : Nat.Coprime 4782969 10) hcu
  have hc : (m-10).Coprime G := by
    let t := Nat.gcd (m-10) G
    have ht : t ∣ G := Nat.gcd_dvd_right _ _
    have hm : t ∣ m := dvd_mul_of_dvd_left ht l
    have ht' : t ∣ 10 := by
      have h := Nat.dvd_sub hm (Nat.gcd_dvd_left (m-10) G)
      rwa [show m-(m-10) = 10 by omega] at h
    have h := Nat.dvd_gcd ht ht'
    rw [hcop.gcd_eq_one] at h
    exact Nat.eq_one_of_dvd_one h
  have hlin : G*a m = H+10*(m-10) := by
    have h10 : 10 ≤ m := by omega
    have heq : G*a m + 100 = H + 10*m := by
      rw [ha]
      unfold m H
      ring
    omega
  rw [fits, ← hc.dvd_mul_left, show G*(10*a m*10^d+1) =
      (m-10)*(10*10^(d+1))+(H*10^(d+1)+G) by
        rw [show G*(10*a m*10^d+1) = (G*a m)*10^(d+1)+G by ring,hlin]
        ring]
  exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).symm

#print axioms variable_prefix

end DecimalFixedPoint.Progression
