import BatchRecovery

/-!
# Recording the middle prime in each row

When the right-hand part of the decimal word is shared, two residues
determine every middle prime. When the left-hand part is shared, two
rounded integers leave at most three choices per row.
-/

namespace DecimalFixedPoint.Batch

variable {f : ℕ → ℕ} {b P R i I p A C x u m Z c : ℕ}

theorem read_suffix (hR : 0 < R) (hc : C < R) (hp : p < P)
    (he : (x+R*i)*u = R*(A*P+p)+C) :
    p = ((x*u/R)%P+(u%P)*i)%P := by
  have hx : x*u = R*(x*u/R)+C := by
    have hm := congrArg (fun v => v % R) he
    change (x+R*i)*u % R = _ % R at hm
    rw [add_mul, mul_assoc R, Nat.add_mul_mod_self_left,
      add_comm (R*_), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc] at hm
    rw [← hm, Nat.div_add_mod]
  have ha : x*u/R+u*i = A*P+p := by
    apply Nat.mul_left_cancel hR
    nlinarith only [he,hx]
  calc
    p = (A*P+p)%P := by simp [Nat.add_mod, Nat.mod_eq_of_lt hp]
    _ = _ := by
      rw [← ha]
      exact Nat.ModEq.add (show x*u/R ≡ x*u/R%P [MOD P] from (Nat.mod_mod _ _).symm)
        ((show u ≡ u%P [MOD P] from (Nat.mod_mod _ _).symm).mul_right i)

/-- A row with the common suffix product in the column 'shared'. -/
def Suffix {h : ℕ} (R P : ℕ) (x : Rows h) : Prop :=
  ∀ j, ∃ A C, C < R ∧ x.prime j < P ∧
    x.value (d := R) j*x.shared = R*(A*P+x.prime j)+C

theorem four_rows {B K : ℕ} (s : Finset (Rows 4))
    (hR : 0 < R) (hp : 0 < P) (hb : 0 < b)
    (hs : ∀ x ∈ s, Fits f R K b x)
    (hi : ∀ x ∈ s, ∀ j, x.idx j < I)
    (hl : ∀ x ∈ s, x.start < B*b^4)
    (hr : ∀ x ∈ s, Suffix R P x) :
    s.card ≤ P^2*(I^4*B) := by
  let tag : s → Fin P × Fin P := fun x =>
    (⟨(x.val.start*x.val.shared/R)%P,Nat.mod_lt _ hp⟩,
     ⟨x.val.shared%P,Nat.mod_lt _ hp⟩)
  have htag (x : s) (j) :
      x.val.prime j = ((tag x).1.val+(tag x).2.val*x.val.idx j)%P := by
    obtain ⟨_,_,hc,hq,he⟩ := hr _ x.property j
    exact read_suffix hR hc hq he
  have he (x y : s) (ht : tag x = tag y) (hi' : x.val.idx = y.val.idx) :
      x.val.prime = y.val.prime := by
    funext j
    rw [htag x,htag y,ht,hi']
  simpa only [Fintype.card_prod, Fintype.card_fin, sq] using
    count s (by decide) hR hb hs hi hl tag he

theorem read_prefix (hR : 0 < R) (hi : i < I)
    (hc : C < R) (hz : Z*m+c = A*R)
    (he : (Z+i)*m = A*R+R*p+C) :
    let t := (I*m/R)*i/I
    t ≤ p+c/R+1 ∧ p+c/R+1-t < 3 := by
  let k := I*m/R
  let e := c/R
  let t := k*i/I
  have hI : 0 < I := by omega
  have hc₁ : R*e ≤ c := Nat.mul_div_le c R
  have hc₂ : c < R*(e+1) := Nat.lt_mul_div_succ _ hR
  have hm : i*m = R*p+c+C := by nlinarith only [he,hz]
  have h₁ : R*(p+e) ≤ i*m := by rw [hm]; nlinarith only [hc₁,Nat.zero_le C]
  have h₂ : i*m < R*(p+e+2) := by rw [hm]; nlinarith only [hc,hc₂]
  have hk₁ : R*k ≤ I*m := Nat.mul_div_le _ _
  have hk₂ : I*m < R*(k+1) := Nat.lt_mul_div_succ _ hR
  have hl : I*(p+e) < k*i+I := by
    apply Nat.lt_of_mul_lt_mul_left (a := R)
    nlinarith only [Nat.mul_le_mul_right I h₁, Nat.mul_le_mul_right i hk₂.le,
      Nat.mul_lt_mul_of_pos_left hi hR]
  have hu : k*i < I*(p+e+2) := by
    apply Nat.lt_of_mul_lt_mul_left (a := R)
    nlinarith only [Nat.mul_le_mul_right i hk₁, Nat.mul_lt_mul_of_pos_left h₂ hI]
  have ht : t < p+e+2 := (Nat.div_lt_iff_lt_mul hI).mpr (by rwa [mul_comm (p+e+2)])
  have ht' : p+e < t+2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := I)
    have hr : k*i < I*(t+1) := Nat.lt_mul_div_succ _ hI
    nlinarith only [hl,hr]
  change t ≤ p+e+1 ∧ p+e+1-t < 3
  omega


def Prefix {h : ℕ} (f : ℕ → ℕ) (R P : ℕ) (x : Rows h) : Prop :=
  x.start = f x.shared*P*R/x.shared ∧
  ∀ j, ∃ C, C < R ∧
    x.value (d := 1) j*x.shared = f x.shared*P*R+R*x.prime j+C

theorem five_rows {B J E : ℕ} (s : Finset (Rows 5))
    (hR : 0 < R) (hb : 0 < b)
    (hs : ∀ x ∈ s, Fits f 1 1 b x)
    (hi : ∀ x ∈ s, ∀ j, x.idx j < I)
    (hl : ∀ x ∈ s, x.start < B*b^5)
    (hr : ∀ x ∈ s, Prefix f R P x)
    (h₁ : ∀ x ∈ s, I*x.shared < J*R)
    (h₂ : ∀ x ∈ s, x.shared ≤ E*R)
    (h₃ : ∀ x ∈ s, 0 < x.shared) :
    s.card ≤ (J*(E*3^5))*(I^5*B) := by
  let c (x : s) := f x.val.shared*P*R%x.val.shared
  let k (x : s) := I*x.val.shared/R
  let t (x : s) (j : Fin 5) := k x*x.val.idx j/I
  let g (x : s) (j : Fin 5) := x.val.prime j+c x/R+1-t x j
  have aux (x : s) (j : Fin 5) : t x j ≤ x.val.prime j+c x/R+1 ∧ g x j < 3 := by
    have hz : x.val.start*x.val.shared+c x = f x.val.shared*P*R := by
      rw [(hr _ x.property).1, mul_comm]
      exact Nat.div_add_mod _ _
    obtain ⟨_,hc,he⟩ := (hr _ x.property).2 j
    simp only [Rows.value,one_mul] at he
    exact read_prefix hR (hi _ x.property j) hc hz he
  have hc (x : s) : c x/R < E := by
    exact (Nat.div_lt_iff_lt_mul hR).mpr
      ((Nat.mod_lt _ (h₃ _ x.property)).trans_le (h₂ _ x.property))
  let tag : s → Fin J × Fin E × (Fin 5 → Fin 3) := fun x =>
    (⟨k x,(Nat.div_lt_iff_lt_mul hR).mpr (h₁ _ x.property)⟩,
     ⟨c x/R,hc x⟩,fun j => ⟨g x j,(aux x j).2⟩)
  have he (x y : s) (ht : tag x = tag y) (hi' : x.val.idx = y.val.idx) :
      x.val.prime = y.val.prime := by
    have ek : k x = k y := congrArg (fun v => v.1.val) ht
    have ec : c x/R = c y/R := congrArg (fun v => v.2.1.val) ht
    funext j
    have eq : g x j = g y j := congrArg (fun v => (v.2.2 j).val) ht
    have et : t x j = t y j := by simp only [t,ek,hi']
    have hx := (aux x j).1
    have hy := (aux y j).1
    unfold g at eq
    omega
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] using
    count s (by decide) (by decide) hb hs hi hl tag he

#print axioms four_rows
#print axioms five_rows

end DecimalFixedPoint.Batch
