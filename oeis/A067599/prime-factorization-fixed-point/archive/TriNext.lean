import TriLarge

/-!
# Five specific quotients suffice up to 566,269 digits

All other terms in this range have already been excluded or have a
proper divisor verified by the kernel below. No primality claims about
the five exceptions are built into the reduction.
-/

namespace DecimalFixedPoint.Tri

private def divisor (d : ℕ) : ℕ :=
  match d with
  | 240938 => 3
  | 241639 => 36838537
  | 241951 => 669583
  | 247146 => 39683371259388023
  | 249954 => 4789
  | 270260 => 193026530591
  | 298195 => 427
  | 300364 => 35971117
  | 322281 => 18260589781
  | 329319 => 331
  | 333056 => 24593
  | 339530 => 1403
  | 350774 => 15226021
  | 361868 => 2727343
  | 362011 => 364789027
  | 367896 => 182628820921709
  | 374024 => 107867
  | 396958 => 11963
  | 399579 => 4399
  | 400882 => 997327
  | 401184 => 64918439
  | 403122 => 131
  | 426554 => 1485023
  | 429076 => 41651
  | 451594 => 2639
  | 465132 => 6797
  | 468541 => 1097
  | 485808 => 43
  | 502004 => 927973099
  | 507110 => 1827263
  | 507363 => 149
  | 512488 => 39431686436917
  | 523789 => 2125569913
  | 526747 => 28319
  | 527137 => 196876954184377
  | 531401 => 6032501301478559441000233
  | 552414 => 1109
  | _ => 0

def shortlist : List (ℕ × ℕ × ℕ) :=
  [ (239790, 3272471, 366720),
    (262474, 83339, 35730),
    (345812, 83339, 35730),
    (360790, 250037, 36730),
    (429150, 83339, 35730) ]

private def rowTest (x : Family) (i : ℕ) : Bool :=
  let d := x.d+x.h*i
  if d < 239790 ∨ 566270 ≤ d then true
  else decide ((d,x.m-10,x.c) ∈ shortlist) || proper (x.m-10) x.c d (divisor d)

private def familyTest (x : Family) : Bool :=
  decide (566270 ≤ x.d+x.h*11) && (List.range 11).all (rowTest x)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkedFamily : catalogue.live.all familyTest = true := by decide +kernel

theorem only_five {x : Family} (hx : x ∈ catalogue.live) {i : ℕ} (hp : (x.term i).Prime)
    (hd : (Nat.digits 10 (x.term i)).length < 566270) :
    (x.d+x.h*i,x.m-10,x.c) ∈ shortlist := by
  have hv := large hx hp
  have ht := (Tree.feasible verified hx).1
  rw [ht.digits i] at hd hv
  have hc := List.all_eq_true.mp checkedFamily x hx
  rw [familyTest,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hi : i < 11 := by
    by_contra! h'
    exact hd.not_ge (hc.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h') _))
  have hf := List.all_eq_true.mp hc.2 i (List.mem_range.mpr hi)
  simp only [rowTest,if_neg (not_or.mpr ⟨hv.not_gt,hd.not_ge⟩),Bool.or_eq_true,
    decide_eq_true_eq] at hf
  exact hf.resolve_right (fun h => all_composite (h := 0) h
    (by rw [powMod_eq _ _ _ _ (by decide),pow_zero]) (by decide) 0 hp)

/-- A uniform way to turn the remaining tests into a digit bound. -/
theorem bound_of_tests {D : ℕ} (hD : D ≤ 566270)
    (checked : ∀ d b c, (d,b,c) ∈ shortlist → d < D → ¬Nat.Prime ((c*10^d+1)/b))
    {x : Family} (hx : x ∈ catalogue.live) {i : ℕ} (hp : (x.term i).Prime) :
    D ≤ (Nat.digits 10 (x.term i)).length := by
  by_contra! h
  have hh := only_five hx hp (h.trans_le hD)
  rw [(Tree.feasible verified hx).1.digits i] at h
  exact checked _ _ _ hh h hp

end DecimalFixedPoint.Tri
