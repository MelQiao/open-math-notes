import SharedArch
import SharedLocal

/-! # Incompatibility between the real and modular specializations -/

namespace DecimalFixedPoint.Shared

/-- Conditions on the two directions when the place value is set to zero.
Here U, c denote P*K and 4*P^2*E, respectively. -/
def Obstruction (Q W J U c : ℤ) : Prop :=
  (c < 0 ∧ W < 0 ∧ Q-W < 0) ∨
  (0 < W^2*c ∧ Q+W ≠ 0 ∧ 900*(Q-W)^2 ≤ (Q+W)^2 ∧
    100*U^2 ≤ W^2*c ∧ (Q*U-W^2*J)^2 ≤ 9*(Q+W)^2*(W^2*c))

variable {P Q R W J K E T S Z H L m : ℤ} {j : ℕ}

private theorem large_place (hH : 1000 ≤ H) (hT : 100*H^3 ≤ T)
    (hP : 1 ≤ P) (hp : P ≤ H) (hQ : |Q| ≤ H) (hR : |R| ≤ H) (hL : L=P*T+Q) :
    1 ≤ T ∧ T ≤ 2*L ∧ L ≤ 2*H*T ∧ T^2 ≤ 4*(L^2+R) ∧ L^2+R ≤ 5*H^2*T^2 ∧
    4*H^2*T ≤ L^2+R ∧ 4*H^3 ≤ L^2+R := by
  have hh : 1 ≤ H := by omega
  have h₁ : H ≤ H^2 := by simpa using pow_le_pow_right₀ hh (show 1 ≤ 2 by decide)
  have h₂ : H^2 ≤ H^3 := pow_le_pow_right₀ hh (by decide)
  have ht : 1 ≤ T := by omega
  have h₃ : H ≤ H*T := le_mul_of_one_le_right (by omega) ht
  have h₄ : T ≤ T^2 := by simpa using pow_le_pow_right₀ ht (show 1 ≤ 2 by decide)
  obtain ⟨hu,hv⟩ := abs_le.mp hQ
  obtain ⟨ha,hb⟩ := abs_le.mp hR
  have h₅ : 3*T ≤ 4*L := by linarith only [hL,hu,hT,h₁,h₂,hH,
    mul_le_mul_of_nonneg_right hP (by omega : 0 ≤ T)]
  have h₆ : L ≤ 2*H*T := by linarith only [hL,hv,h₃,
    mul_le_mul_of_nonneg_right hp (by omega : 0 ≤ T)]
  have hd : T^2 ≤ 4*(L^2+R) := by
    linarith only [ha,h₁,h₂,hT,h₄,hH,pow_le_pow_left₀ (by omega) h₅ 2]
  have hh' : 0 < H := by omega
  have ht' : 0 < T := by omega
  refine ⟨ht,by omega,h₆,hd,?_,?_,?_⟩
  · have he : H ≤ H^2*T^2 := h₁.trans (le_mul_of_one_le_right (sq_nonneg H) (by omega))
    linarith only [he,hb,pow_le_pow_left₀ (by omega) h₆ 2]
  · have he : 16*H^2 ≤ T := by omega
    linarith only [hd,mul_le_mul_of_nonneg_right he ht'.le]
  · linarith only [hd,h₄,hT,show 0 ≤ H^3 by positivity]

/-- No solution of the translated quadratic can have two place values
that satisfy all the gap inequalities. -/
theorem incompatible (hH : 1000 ≤ H) (hT : 100*H^3 ≤ T) (hS : 1 ≤ S)
    (hP : 1 ≤ P) (hp : P ≤ H) (hQ : |Q| ≤ H) (hR : |R| ≤ H)
    (hJ : |J| ≤ H) (hK : |K| ≤ H) (hE : |E| ≤ H)
    (hw : |W| ≤ H) (hl : |Q+W| ≤ H) (hr : |Q-W| ≤ H) (hW : Q^2+R=W^2)
    (he : Z^2=S^2*((P*T+Q)^2+R)+S*(J*T+K)+E)
    (ho : Obstruction Q W J (P*K) (4*P^2*E))
    (hj : 2 ≤ j) (h₁ : H^(4*j)*S ≤ T^j) (h₂ : H^(4*j)*T^j ≤ T^2*S)
    (h₃ : H^(4*j) ≤ T) (hm : H^(8*j-1) < m) (hmS : m ∣ S) (hmT : m ∣ T) : False := by
  let L := P*T+Q
  let t : State := ⟨2*P*S,2*P*|Z|,J,P*K-J*Q⟩
  let c := 4*P^2*E
  obtain ⟨ht,h₄,h₅,hd,hd',hh,hh'⟩ := large_place hH hT hP hp hQ hR (L:=L) rfl
  have hp' : 0 < P := by omega
  have hH' : 0 < H := by omega
  have hs : 0 < S := by omega
  have ht' : 0 < T := by omega
  have hL : t.form L=P*(J*T+K) := by dsimp [State.form,t,L];ring
  have hq : t.form Q=P*K := by dsimp [State.form,t];ring
  have hA : |t.form Q| ≤ H^2 := by
    rw [hq,abs_mul,abs_of_pos hp',sq]
    gcongr
  have hf : |t.form L| ≤ 2*H^2*T := by
    rw [hL,abs_mul,abs_of_pos hp']
    have hu : |J*T+K| ≤ 2*H*T := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_pos ht']
      linarith only [hK,mul_le_mul_of_nonneg_right hJ ht'.le,le_mul_of_one_le_right hH'.le ht]
    calc
      _ ≤ H*(2*H*T) := by gcongr
      _ = _ := by ring
  have ha : |t.a| ≤ 2*H^2 := by
    exact hJ.trans (by nlinarith)
  have hb : |t.b| ≤ 2*H^2 := by
    change |P*K-J*Q| ≤ _
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos hp',abs_mul]
    calc
      _ ≤ H*H+H*H := by gcongr
      _ = _ := by ring
  have hc : |c| ≤ 4*H^3 := by
    unfold c
    rw [abs_mul,abs_of_pos (by positivity : 0 < 4*P^2)]
    calc
      _ ≤ 4*H^2*H := by gcongr
      _ = _ := by ring
  have he' : t.y^2=(L^2+R)*t.x^2+2*t.form L*t.x+c := by
    rw [hL]
    dsimp [t,c,L]
    rw [mul_pow,sq_abs,he]
    ring
  have hz : (walk L R t j).x=0 := by
    refine forced_zero hH ht hS h₄ h₅ hd hd' hR ha hb ?_ ?_ ?_ hf hc ?_ (hc.trans hh')
      he' hj h₁ h₂ h₃
    · change 2*S ≤ 2*P*S
      gcongr
      omega
    · change 2*P*S ≤ 2*H*S
      gcongr
    · change 0 ≤ 2*P*|Z|
      positivity
    · linarith only [hf,hh]
  have hmL : L ≡ Q [ZMOD m] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show Q-L= -(P*T) by unfold L;ring]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right hmT _)
  have hmx : t.x ≡ 0 [ZMOD m] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hmS _)
  have hmy : t.y^2 ≡ c [ZMOD m] := by
    rw [he']
    simpa using (((hmx.pow 2).mul_left (L^2+R)).add
      (hmx.mul_left (2*t.form L))).add_right c
  have eq := vanish_exact (by omega : 116 ≤ H) hj hm hR hQ hw hl hr ha hb hA hc
    hmL hW hmx hmy hz
  rcases ho with ⟨h₆,h₇,h₈⟩|⟨h₆,h₇,h₈,h₉,h₁₀⟩
  · exact negative_obstruction h₆ h₇ h₈ hj eq
  · refine positive_obstruction hW h₆ h₇ h₈ ?_ ?_ hj eq
    · rwa [hq]
    · rw [hq]
      exact h₁₀

end DecimalFixedPoint.Shared
