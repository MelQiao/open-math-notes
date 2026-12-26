import BalanceCode
import BalanceLimit

/-! # The last prime can be left completely unrestricted within its width -/

namespace DecimalFixedPoint.Balance

def suffix (l : List Block) (q : ℕ) := l.map Block.p ++ [q]

variable {m X q : ℕ} {j : Block} {l : List Block} {L V : ℝ}

private theorem scaled_product (h : Good X l) (hx : 0 < X) {t : ℝ}
    (ht : (m:ℝ)*tops l*q = 10^(l.length+1)*bots l*X*L*(1+t)) :
    L*scale (errors X l ++ [t]) =
      ((m*(suffix l q).prod:ℕ):ℝ)/(10*X:ℝ)^(suffix l q).length := by
  have hb : (0:ℝ) < bots l := by exact_mod_cast h.bots_pos
  rw [scale_append,scale_cons,show scale [] = 1 by rfl,mul_one]
  simp only [suffix,List.length_append,List.length_map,List.length_cons,List.length_nil,
    zero_add,List.prod_append,List.prod_cons,List.prod_nil,mul_one,Nat.cast_mul,mul_pow]
  have he := h.product hx
  rw [eq_div_iff (pow_ne_zero _ (by positivity))] at he
  rw [eq_div_iff (by positivity)]
  calc
    _ = ((10:ℝ)^(l.length+1)*bots l*X*L*(1+t))*scale (errors X l)*X^l.length /
        bots l := by
      rw [eq_div_iff hb.ne']
      ring
    _ = m*((tops l:ℝ)*scale (errors X l)*X^l.length)*q/bots l := by rw [← ht]; ring
    _ = _ := by rw [he]; field_simp

theorem Good.join (h : Good X l) (hx : 0 < X) (hm : 0 < m)
    (hL : 0 < L) (hi : Whole (bots l) L) (q : ℕ) :
    ∃ V t : ℝ, Whole (m*tops l*bots l) V ∧
      V*(1+t) = (q:ℝ)/X ∧
      (m:ℝ)*tops l*q = 10^(l.length+1)*bots l*X*L*(1+t) ∧
      L*scale (errors X l ++ [t]) =
        ((m*(suffix l q).prod:ℕ):ℝ)/(10*X:ℝ)^(suffix l q).length := by
  let V := (10:ℝ)^(l.length+1)*bots l*L/(m*tops l:ℝ)
  let t := (q:ℝ)/X/V-1
  have hp : (0:ℝ) < tops l := by exact_mod_cast h.tops_pos
  have hb : (0:ℝ) < bots l := by exact_mod_cast h.bots_pos
  have hv : 0 < V := by unfold V; positivity
  have he : V*(1+t) = (q:ℝ)/X := by
    unfold t
    rw [show 1+((q:ℝ)/X/V-1) = (q:ℝ)/X/V by ring,mul_div_cancel₀ _ hv.ne']
  have ht : (m:ℝ)*tops l*q = 10^(l.length+1)*bots l*X*L*(1+t) := by
    unfold V at he
    field_simp at he
    linarith
  refine ⟨V,t,?_,he,ht,scaled_product h hx ht⟩
  obtain ⟨k,hk⟩ := hi
  refine ⟨(10:ℤ)^(l.length+1)*k*bots l,?_⟩
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,← hk]
  unfold V
  rw [Nat.cast_mul,Nat.cast_mul]
  field_simp

theorem Good.second (h : Good X (j::l)) (hx : 0 < X) {t : ℝ}
    (hv : Whole (m*tops (j::l)*bots (j::l)) V)
    (he : V*(1+t) = (q:ℝ)/X) :
    ∃ r rs y ys v,
      suffix (j::l) q = j.p::r::rs ∧
      (errors X (j::l) ++ [t]) = changeAt X j::y::ys ∧
      Whole (m*tops (j::l)*bots (j::l)) v ∧ v*(1+y) = (r:ℝ)/X := by
  cases l with
  | nil => exact ⟨q,[],t,[],V,rfl,rfl,hv,he⟩
  | cons a l =>
    refine ⟨a.p,suffix l q,changeAt X a,errors X l ++ [t],main a,
      rfl,rfl,?_,h.tail.head.value hx⟩
    apply h.tail.head.main_whole.expand
    change a.c ∣ m*tops (j::a::l)*(j.c*(a.c*bots l))
    exact ⟨m*tops (j::a::l)*j.c*bots l,by ring⟩

end DecimalFixedPoint.Balance
