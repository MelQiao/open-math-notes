import AffineUnit

/-! # Removing the common divisor and retaining the valuation equation -/

namespace DecimalFixedPoint.Affine
variable {l m d C X Y Z P H Q T i j : ℕ}

def Linear (l m d C X Y Z : ℕ) : Prop :=
  d*X.factorization l + Z.factorization l + (d+1)*Y.factorization m =
    d*X.factorization m + Z.factorization m + d*C + (d+1)*Y.factorization l

private theorem shrink (h : Linear l m d C X Y Z)
    (ha : i ≤ X.factorization l) (hb : i ≤ Y.factorization l) (hc : i ≤ Z.factorization l)
    (he : j ≤ X.factorization m) (hf : j ≤ Y.factorization m) (hg : j ≤ Z.factorization m) :
    d*(X.factorization l-i)+(Z.factorization l-i)+(d+1)*(Y.factorization m-j) =
    d*(X.factorization m-j)+(Z.factorization m-j)+d*C+(d+1)*(Y.factorization l-i) := by
  have eq {u a : ℕ} (h : a ≤ u) (k : ℕ) : k*u=k*(u-a)+k*a := by
    rw [← mul_add,Nat.sub_add_cancel h]
  unfold Linear at h
  rw [eq ha,eq hf,eq he,eq hb,Nat.succ_mul d i,Nat.succ_mul d j] at h
  omega

private theorem factor (hlm : Axes l m) (hi : i ≤ X.factorization l)
    (hj : j ≤ X.factorization m) (h : core X=T*P) :
    X=(T*l^i*m^j)*(P*(l^(X.factorization l-i)*m^(X.factorization m-j))) := by
  calc
    X = core X*l^X.factorization l*m^X.factorization m := hlm.expr X
    _ = T*P*(l^i*l^(X.factorization l-i))*(m^j*m^(X.factorization m-j)) := by
      rw [h,← pow_add,← pow_add,Nat.add_sub_of_le hi,Nat.add_sub_of_le hj]
    _ = _ := by ring

theorem normalize (hlm : Axes l m) (hd : 1 ≤ d)
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z) (ht : 0 < T)
    (hb : Balance d X Y Z) (hv : Linear l m d C X Y Z)
    (hp : core X=T*P) (hh : core Y=T*H) (hq : core Z=T*Q) :
    ∃ x y z, Shape l m C d x y z ∧ Balance d (P*x) (H*y) (Q*z) := by
  obtain ⟨ha,ha',ha'',h1⟩ := hb.slots hlm.prime.1 hx hy hz
  obtain ⟨he,he',he'',h2⟩ := hb.slots hlm.prime.2 hx hy hz
  have hs := shape_of hlm.prod hd h1 h2 (shrink hv ha ha' ha'' he he' he'')
  refine ⟨_,_,_,hs,?_⟩
  have hl := hlm.prime.1.pos
  have hm := hlm.prime.2.pos
  apply Balance.cancel (T:=T*l^cut X Y l*m^cut X Y m) (by positivity)
  rw [← factor hlm ha he hp,← factor hlm ha' he' hh,← factor hlm ha'' he'' hq]
  exact hb

end DecimalFixedPoint.Affine
