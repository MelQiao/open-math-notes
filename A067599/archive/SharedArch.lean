import SharedLift
import SharedReal

/-! # The step at which the integer recurrence must vanish -/

namespace DecimalFixedPoint.Shared

variable {L R H T S c : ℤ} {t : State} {j : ℕ}

private theorem mode_real (w : ℝ) (hw : w^2 = ((L^2+R : ℤ) : ℝ)) (t : State) (j : ℕ) :
    ((walk L R t j).trace L R : ℝ)+w*(walk L R t j).y =
      (L-w)^j*((t.trace L R : ℝ)+w*t.y) := by
  induction j with
  | zero => rw [walk,pow_zero,one_mul]
  | succ i ih =>
    rw [trace_step,y_step,pow_succ' (L-w),mul_assoc (L-w),← ih]
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_sub,Int.cast_mul,← hw]
    ring

private theorem rejoin (w : ℝ) (hw : w^2 = ((L^2+R : ℤ) : ℝ)) (t : State) (j : ℕ) :
    2*((L^2+R : ℤ) : ℝ)*(walk L R t j).x =
    (L-w)^j*((t.trace L R : ℝ)+w*t.y) + (L+w)^j*((t.trace L R : ℝ)-w*t.y) -
    2*(walk L R t j).form L := by
  have hu := mode_real (-w) (by rw [neg_sq]; exact hw : (-w)^2 = ((L^2+R : ℤ) : ℝ)) t j
  simp only [sub_neg_eq_add,neg_mul,← sub_eq_add_neg] at hu
  rw [← mode_real w hw t j,← hu]
  unfold State.trace
  push_cast
  ring

private theorem form_size (hH : 1 ≤ H) (hT : 1 ≤ T) (hl : T ≤ 2*L)
    (hl' : L ≤ 2*H*T) (hR : |R| ≤ H)
    (ha : |t.a| ≤ 2*H^2) (hb : |t.b| ≤ 2*H^2) (j : ℕ) :
    |(walk L R t j).form L| ≤ 6*H^(j+3)*T := by
  have hp : 0 < H := by omega
  have ht : 0 < T := by omega
  have hln : 0 ≤ L := by omega
  obtain ⟨h₁,h₂⟩ := walk_height hH hR ha hb L j
  unfold State.form
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ L)]
  calc
    _ ≤ 2*H^(j+2)*(2*H*T)+2*H^(j+3)*T := by
      refine add_le_add (by gcongr) (h₂.trans ?_)
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hT)
      gcongr
      omega
    _ = _ := by ring

/-- A nonnegative initial y-coordinate on the translated quadratic,
with the two balanced powers, gives an exact zero at step j. -/
theorem forced_zero (hH : 1000 ≤ H) (hT : 1 ≤ T) (hS : 1 ≤ S)
    (hl : T ≤ 2*L) (hl' : L ≤ 2*H*T)
    (hD : T^2 ≤ 4*(L^2+R)) (hD' : L^2+R ≤ 5*H^2*T^2)
    (hR : |R| ≤ H) (ha : |t.a| ≤ 2*H^2) (hb : |t.b| ≤ 2*H^2)
    (hx : 2*S ≤ t.x) (hx' : t.x ≤ 2*H*S) (hy : 0 ≤ t.y)
    (hF : |t.form L| ≤ 2*H^2*T) (hc : |c| ≤ 4*H^3)
    (hF' : 2*|t.form L| ≤ L^2+R) (hc' : |c| ≤ L^2+R)
    (he : t.y^2 = (L^2+R)*t.x^2+2*t.form L*t.x+c)
    (hj : 2 ≤ j)
    (h₁ : H^(4*j)*S ≤ T^j) (h₂ : H^(4*j)*T^j ≤ T^2*S)
    (h₃ : H^(4*j) ≤ T) : (walk L R t j).x = 0 := by
  have hL : |L^2-(L^2+R)| ≤ H := by rw [sub_add_cancel_left,abs_neg]; exact hR
  have hs := form_size (by omega) hT hl hl' hR ha hb j
  have h₀ : 0 < (T:ℝ) := by exact_mod_cast (show 0<T by omega)
  have hd : 0 ≤ ((L^2+R : ℤ) : ℝ) := by
    exact_mod_cast (show 0 ≤ L^2+R by linarith only [hD,sq_nonneg T])
  let w := Real.sqrt ((L^2+R : ℤ) : ℝ)
  have hw : w^2 = ((L^2+R : ℤ) : ℝ) := Real.sq_sqrt hd
  have hw' : 0 ≤ w := Real.sqrt_nonneg _
  have hu : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1≤H by omega)
  obtain ⟨h₄,h₅⟩ := directions_size (L:=(L:ℝ)) hu h₀ (by exact_mod_cast hl)
    (by exact_mod_cast hl') (by exact_mod_cast hD') (by exact_mod_cast hL) hw hw'
  obtain ⟨h₆,h₇⟩ := initial_size (S:=(S:ℝ)) (F:=(t.form L:ℝ)) (x:=(t.x:ℝ))
    (y:=(t.y:ℝ)) (V:=(t.trace L R:ℝ)) (c:=(c:ℝ)) hu h₀ (by exact_mod_cast hS)
    (by exact_mod_cast hD) hw hw' (by exact_mod_cast hx) (by exact_mod_cast hx')
    (by exact_mod_cast hy) (by exact_mod_cast hF) (by exact_mod_cast hc)
    (by exact_mod_cast hF') (by exact_mod_cast hc') (by unfold State.trace; push_cast; rfl)
    (by exact_mod_cast he)
  have hz := stop_size (H:=(H:ℝ)) (S:=(S:ℝ)) (D:=((L^2+R:ℤ):ℝ))
    (F:=((walk L R t j).form L:ℝ)) (by exact_mod_cast hH) h₀
    (by exact_mod_cast (show 0<S by omega)) (by exact_mod_cast hD) hj
    (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast h₃)
    h₄ h₅ h₆ h₇ (by exact_mod_cast hs) (rejoin w hw t j)
  have hzi : |(walk L R t j).x| < 1 := by exact_mod_cast hz
  have hn := abs_lt.mp hzi
  omega

end DecimalFixedPoint.Shared
