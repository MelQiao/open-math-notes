import TilePair
import Mathlib.Data.Fintype.Prod

/-! # A square-root bound by counting pairs of exponents -/

namespace DecimalFixedPoint.Tiles

variable {p h i f a c d t : ℕ}

/-- The two ratios supplied by a cyclic substring and a power congruence. -/
structure Box (p h i f a c : ℕ) : Prop where
  hf : 0 < f
  hh : 0 < h
  size : 10^(i-1) < p
  left : a ≤ 10^f
  right : c ≤ 10^f
  ha : ∀ t : ℕ, a*10^t ≠ c
  hc : ∀ t : ℕ, c*10^t ≠ a
  entry : a * 10^i ≡ c [MOD p]
  period : 10^h ≡ 1 [MOD p]

private theorem reduce_exp (hp : 10^h ≡ 1 [MOD p]) {m n : ℕ} (he : m ≡ n [MOD h]) :
    10^m ≡ 10^n [MOD p] := by
  have hw (x : ℕ) : 10^x ≡ 10^(x%h) [MOD p] := by
    have hx := hp.pow (x/h)
    rw [←pow_mul,one_pow] at hx
    simpa only [←pow_add,Nat.mod_add_div,mul_one] using hx.mul_left (10^(x%h))
  have ht : m%h=n%h := he
  exact (hw m).trans (ht.symm ▸ (hw n).symm : 10^(m%h) ≡ 10^n [MOD p])

private theorem small_power (hp : 10^(i-1)<p) (ha : a≤10^f)
    (hs : f*d+t < i) : a^d*10^t<p := by
  have h₁ := Nat.mul_le_mul_right (10^t) (Nat.pow_le_pow_left ha d)
  rw [←pow_mul,←pow_add] at h₁
  exact (h₁.trans (Nat.pow_le_pow_right (by decide) (by omega))).trans_lt hp

private theorem zero_power (hp : 10^(i-1) < p) (ha : a≤10^f) (hc : c≤10^f)
    (he : ∀ j : ℕ, a*10^j ≠ c) (hs : f*d+t < i) (hm : a^d*10^t ≡ c^d [MOD p]) :
    d=0 ∧ t=0 := by
  have ht : c^d < p := by
    simpa only [pow_zero,mul_one] using small_power hp hc (show f*d+0 < i by omega)
  have h := hm.eq_of_lt_of_lt (small_power hp ha hs) ht
  by_cases hd : d=0
  · rw [hd,pow_zero,one_mul,pow_zero] at h
    exact ⟨hd,by by_contra hn;exact (Nat.one_lt_pow hn (by decide : 1<10)).ne' h⟩
  obtain ⟨y,rfl⟩ := (Nat.pow_dvd_pow_iff hd).mp (show a^d ∣ c^d from ⟨10^t,h.symm⟩)
  by_cases ha' : a=0
  · exact False.elim (he 0 (by rw [ha',zero_mul,zero_mul]))
  rw [mul_pow] at h
  have hh := Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero ha') d) h
  have hv := congrArg (fun n : ℕ => n.factorization 2) hh
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    show Nat.factorization 10 2=1 by decide +kernel,mul_one] at hv
  rw [hv,mul_comm d,pow_mul] at hh
  exact False.elim (he _ (congrArg (a * ·) (Nat.pow_left_injective hd hh)))

private theorem Box.forward (H : Box p h i f a c) (hs : f*d+t < i)
    (he : i*d ≡ t [MOD h]) : d=0 ∧ t=0 := by
  have hx := H.entry.pow d
  rw [mul_pow,←pow_mul] at hx
  exact zero_power H.size H.left H.right H.ha hs
    (((reduce_exp H.period he).mul_left (a^d)).symm.trans hx)

private theorem Box.backward (H : Box p h i f a c) (hs : f*d+t < i)
    (he : i*d+t ≡ 0 [MOD h]) : d=0 ∧ t=0 := by
  have hx := (H.entry.pow d).mul_right (10^t)
  rw [mul_pow,←pow_mul,mul_assoc,←pow_add] at hx
  have hh := (reduce_exp H.period he).mul_left (a^d)
  rw [pow_zero,mul_one] at hh
  exact zero_power H.size H.right H.left H.hc hs (hx.symm.trans hh)

private theorem Box.compare (H : Box p h i f a c) {x y u v : ℕ}
    (hx : x < i) (hy : y < i) (hs : x+y=u+v+2*(f*d))
    (hc : i*d+f*d+u ≡ x [MOD h]) : x=u ∧ y=v := by
  rcases le_total (f*d+u) x with ht|ht
  · obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le ht
    have hm : i*d ≡ t [MOD h] := by
      rw [he,add_assoc,add_comm (f*d+u) t] at hc
      exact Nat.ModEq.add_right_cancel' _ hc
    obtain ⟨hd,ht⟩ := H.forward (show f*d+t < i by omega) hm
    subst d
    simp only [mul_zero] at *
    omega
  obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le ht
  have hm : i*d+t ≡ 0 [MOD h] := by
    rw [add_assoc,he,add_comm x t,←add_assoc] at hc
    exact Nat.ModEq.add_right_cancel' x (by simpa only [zero_add] using hc)
  obtain ⟨hd,ht⟩ := H.backward (show f*d+t < i by omega) hm
  subst d
  simp only [mul_zero] at *
  omega

private def residue (h i f x y : ℕ) :=
  (i+f)*((x+y)/(2*f)) + (h-1)*x

private theorem collision {x y u v : ℕ} (hh : 0 < h)
    (hm : residue h i f x y ≡ residue h i f u v [MOD h])
    (hd : (x+y)/(2*f)=(u+v)/(2*f)+d) : i*d+f*d+u ≡ x [MOD h] := by
  have he := hm.add_right (x+u)
  unfold residue at he
  have hr (l m s : ℕ) : l+(h-1)*m+(m+s)=h*m+(l+s) := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hh
    rw [hj,show 1+j-1=j by omega]
    ring
  rw [hr,add_comm x u,hr,hd,mul_add,add_mul i f d] at he
  have he' := Nat.modulus_mul_add_modEq_iff.mp he
  have he'' := (Nat.modulus_mul_add_modEq_iff.mp he'.symm).symm
  rw [add_assoc] at he''
  exact Nat.ModEq.add_left_cancel' _ he''

private theorem Box.ordered (H : Box p h i f a c) {x y u v : ℕ} (hx : x < i) (hy : y < i)
    (hs : (x+y)%(2*f)=(u+v)%(2*f))
    (hm : residue h i f x y ≡ residue h i f u v [MOD h])
    (hl : (u+v)/(2*f) ≤ (x+y)/(2*f)) : x=u ∧ y=v := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hl
  have h₁ := Nat.mod_add_div (x+y) (2*f)
  have h₂ := Nat.mod_add_div (u+v) (2*f)
  rw [hs,hd,Nat.mul_add,mul_assoc 2 f d] at h₁
  exact H.compare hx hy (by omega) (collision H.hh hm hd)

/-- A length-i entry with end rotations unrelated by powers of ten and order dividing h. -/
theorem Box.bound (H : Box p h i f a c) : i^2 ≤ 2*f*h := by
  let key (z : Fin i × Fin i) : Fin (2*f) × Fin h :=
    (⟨(z.1.val+z.2.val)%(2*f),Nat.mod_lt _ (Nat.mul_pos (by decide) H.hf)⟩,
     ⟨residue h i f z.1 z.2%h,Nat.mod_lt _ H.hh⟩)
  have hi : Function.Injective key := by
    rintro ⟨x,y⟩ ⟨u,v⟩ he
    have hs : (x.val+y.val)%(2*f)=(u.val+v.val)%(2*f) :=
      congrArg (fun z => z.1.val) he
    have hm : residue h i f x y ≡ residue h i f u v [MOD h] :=
      congrArg (fun z : Fin (2*f) × Fin h => z.2.val) he
    rcases le_total ((u.val+v.val)/(2*f)) ((x.val+y.val)/(2*f)) with hl|hl
    · obtain ⟨ha,hb⟩ := H.ordered x.isLt y.isLt hs hm hl
      exact Prod.ext (Fin.ext ha) (Fin.ext hb)
    obtain ⟨ha,hb⟩ := H.ordered u.isLt v.isLt hs.symm hm.symm hl
    exact Prod.ext (Fin.ext ha.symm) (Fin.ext hb.symm)
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using Fintype.card_le_of_injective key hi

end DecimalFixedPoint.Tiles
