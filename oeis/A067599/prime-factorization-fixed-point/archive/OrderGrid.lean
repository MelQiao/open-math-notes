import PowerOrder

/-! # A hexagonal set of integer pairs used to bound the order of ten -/

namespace DecimalFixedPoint.PowerOrder

variable {u v t : ℕ}

structure Hex (u v t i j : ℕ) : Prop where
  left : i < 2*(v*t)
  right : j < 2*(u*t)
  low : u*v*t ≤ u*i+v*j
  high : u*i+v*j < 3*(u*v*t)

abbrev Input (u v t : ℕ) := Fin (u*t) × Fin (3*(v*t))

/-- Pair row j with row j+ut. Their total length is 3vt. -/
def point (p : Input u v t) : ℕ × ℕ :=
  let z := v*p.1.val/u
  if p.2.val < v*t+z then (v*t-z+p.2.val,p.1.val)
  else (p.2.val-(v*t+z),u*t+p.1.val)

theorem point_inj : Function.Injective (point (u:=u) (v:=v) (t:=t)) := by
  rintro ⟨⟨j,hj⟩,⟨x,hx⟩⟩ ⟨⟨k,hk⟩,⟨y,hy⟩⟩
  simp only [point]
  split <;> split <;> simp only [Prod.mk.injEq,Fin.mk.injEq] <;> rintro ⟨he,he'⟩
  · subst k
    omega
  · omega
  · omega
  · have hk' : j = k := by omega
    subst k
    omega

theorem in_hex (hu : 0 < u) (hv : 0 < v) (p : Input u v t) :
    Hex u v t (point p).1 (point p).2 := by
  rcases p with ⟨⟨j,hj⟩,⟨x,hx⟩⟩
  let z := v*j/u
  have hz : z < v*t := (Nat.div_lt_iff_lt_mul hu).mpr (by
    linarith only [Nat.mul_lt_mul_of_pos_left hj hv])
  have h₁ : u*z ≤ v*j := Nat.mul_div_le _ _
  have h₂ : v*j < u*(z+1) := Nat.lt_mul_div_succ _ hu
  simp only [point]
  change Hex _ _ _ (if x < v*t+z then (_,_) else (_,_)).1
    (if x < v*t+z then (_,_) else (_,_)).2
  split
  · rename_i h
    have hz' : v*t-z+z=v*t := by omega
    refine ⟨by dsimp; omega,by dsimp; omega,?_,?_⟩
    · dsimp
      linarith only [h₁,congrArg (u*·) hz', Nat.zero_le (u*x)]
    dsimp
    linarith only [h₂,congrArg (u*·) hz',Nat.mul_le_mul_left u h,
      Nat.mul_le_mul_left u (show z+1 ≤ v*t from hz),hu]
  · rename_i h
    have hz' : x-(v*t+z)+(v*t+z)=x := by omega
    refine ⟨by change x-(v*t+z)<2*(v*t); linarith only [hz',hx,Nat.zero_le z],by dsimp; omega,?_,?_⟩
    · dsimp
      linarith only [Nat.zero_le (u*(x-(v*t+z))), Nat.zero_le (v*j)]
    dsimp
    linarith only [h₂,congrArg (u*·) hz',Nat.mul_le_mul_left u hx]

end DecimalFixedPoint.PowerOrder
