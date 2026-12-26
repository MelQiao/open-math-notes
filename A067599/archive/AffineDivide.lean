import AffineRaw
import AffineCells

/-! # The two possible allocations of a prime power in a rational root -/

namespace DecimalFixedPoint.Affine

variable {l m C d M A B i j p w u v U V : ℕ}

theorem Good.coprime (hg : Good M) : M.Coprime (M+100) := by
  have h2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hg.1).symm
  have h5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hg.2).symm
  rw [add_comm,Nat.coprime_add_self_right]
  exact (h2.mul_right h5).pow_right 2

private theorem divisibility (hg : Good M) (huv : u.Coprime v) (h : Root M A d i j u v) :
    core u ∣ M*core A ∧ core v^d ∣ M ∧ M ∣ core v^d*core u := by
  have hc := Nat.Coprime.of_dvd (core_dvd _) (core_dvd _) huv
  unfold Root first second third at h
  have h1 := core_mono ((h.divides u).2.2
    (dvd_mul_of_dvd_right (dvd_mul_left u _) _)
    (dvd_mul_of_dvd_right (dvd_pow (dvd_refl _) (Nat.succ_ne_zero _)) _))
  have h2 := core_mono ((h.divides (v^d)).1
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  have h3 := core_mono ((h.divides M).2.1 (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  simp only [core_mul,core_pow,core_ten,core_eq hg,core_eq hg.add,one_pow,one_mul] at h1 h2 h3
  refine ⟨hc.dvd_of_dvd_mul_right ((hc.pow_right d).dvd_of_dvd_mul_left h1),
    ((hc.symm.pow_left d).pow_right (d+1)).dvd_of_dvd_mul_right h2,?_⟩
  rw [← mul_assoc,mul_comm (core v^d),mul_assoc] at h3
  exact hg.coprime.dvd_of_dvd_mul_left h3

private theorem allocate (hp : p.Prime) (hm : M=p^w) (hd : 1 ≤ d)
    (hc : U.Coprime V) (ha : U ∣ M*B) (hb : V^d ∣ M) (hz : M ∣ V^d*U) :
    ∃ J K, B=J*K ∧ ((V=1 ∧ U=M*J) ∨
      (d ∣ w ∧ V^d=M ∧ V=p^(w/d) ∧ U=J)) := by
  have hm' : 0 < M := by rw [hm];exact pow_pos hp.pos _
  by_cases hv : V=1
  · rw [hv,one_pow,one_mul] at hz
    obtain ⟨J,hJ⟩ := hz
    rw [hJ] at ha
    obtain ⟨K,hK⟩ := Nat.dvd_of_mul_dvd_mul_left hm' ha
    exact ⟨J,K,hK,.inl ⟨hv,hJ⟩⟩
  have hmV := dvd_trans (dvd_pow (dvd_refl V) (Nat.ne_of_gt hd)) hb
  obtain ⟨a,_,he⟩ := (Nat.dvd_prime_pow hp).mp (hm ▸ hmV : V ∣ p^w)
  have hpa : p ∣ V := by
    rw [he]
    exact dvd_pow (dvd_refl _) (fun h => hv (by rw [he,h,pow_zero]))
  have hcu : U.Coprime M := by
    rw [hm]
    exact (hc.of_dvd_right hpa).pow_right w
  have hvd := dvd_antisymm hb (hcu.symm.dvd_of_dvd_mul_right hz)
  have hew : w=a*d := by
    apply Nat.pow_right_injective hp.two_le
    change p^w=p^(a*d)
    rw [pow_mul,← he,hvd,hm]
  obtain ⟨K,hK⟩ := hcu.dvd_of_dvd_mul_left ha
  exact ⟨U,K,hK,.inr ⟨hew.symm ▸ dvd_mul_left d a,hvd,
    by rw [hew,Nat.mul_div_cancel _ hd,he],rfl⟩⟩

theorem produce (hlm : Axes l m) (hp : p.Prime) (hm : M=p^w) (ha : 0 < A)
    (hg : Good M) (hd : 1 ≤ d) (hc : A.factorization l=A.factorization m+C)
    (hu : 0 < u) (hv : 0 < v) (huv : u.Coprime v) (h : Root M A d i j u v) :
    ∃ J K, core A=J*K ∧ Found p w M l m C J K := by
  have hm' : 0 < M := hm.symm ▸ pow_pos hp.pos w
  obtain ⟨ha',hb,hz⟩ := divisibility hg huv h
  obtain ⟨J,K,hK,hV⟩ := allocate hp hm hd
    (Nat.Coprime.of_dvd (core_dvd _) (core_dvd _) huv) ha' hb hz
  have hj : 0 < J := Nat.pos_of_ne_zero (fun h =>
    (core_pos ha).ne' (by rw [hK,h,zero_mul]))
  have hf := @normalize l m d C (first M A d i v) (second M d i u v) (third M d j u)
  have hx : 0 < first M A d i v := by unfold first;positivity
  have hy : 0 < second M d i u v := by unfold second;positivity
  have hs : 0 < third M d j u := by unfold third;positivity
  have ht := valuation (i:=i) (j:=j) (d:=d) hm' ha hu hv hg hlm hc
  refine ⟨J,K,hK,?_⟩
  rcases hV with ⟨h0,hU⟩ | ⟨h1,h2,h3,hU⟩
  · obtain ⟨x,y,z,hxy,hb⟩ := @hf K (M+100) (M*(M*J)^d) (M*J)
      hlm hd hx hy hs (by positivity) h ht
      (by simp only [first,core_mul,core_pow,core_ten,core_eq hg,h0,hK];ring)
      (by simp only [second,core_mul,core_pow,core_ten,core_eq hg.add,h0,hU];ring)
      (by simp only [third,core_mul,core_pow,core_ten,core_eq hg,hU];ring)
    exact ⟨d,x,y,z,hd,hxy,.inl hb⟩
  obtain ⟨x,y,z,hxy,hb⟩ := @hf (M*p^(w/d)*K) (M+100) (J^d) (M*J)
    hlm hd hx hy hs (by positivity) h ht
    (by simp only [first,core_mul,core_pow,core_ten,core_eq hg,hK];rw [h2,h3];ring)
    (by simp only [second,core_mul,core_pow,core_ten,core_eq hg.add,h2,hU];ring)
    (by simp only [third,core_mul,core_pow,core_ten,core_eq hg,hU];ring)
  exact ⟨d,x,y,z,hd,hxy,.inr ⟨h1,hb⟩⟩

end DecimalFixedPoint.Affine
