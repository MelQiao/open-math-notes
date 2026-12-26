import TinyLookup

/-! # First million places beyond the two smallest genuine cofactors -/

namespace DecimalFixedPoint.Tiny

open OeisA67599 Progression Tri

def exceptions : List (ℕ × ℕ × ℕ) := [
  (262474,83339,35730),
  (345812,83339,35730),
  (360790,250037,36730),
  (429150,83339,35730),
  (581045,478943,387310),
  (591544,997991,363720),
  (718259,194471,34740),
  (845840,83339,35730)]

private def divisor : ℕ → ℕ
  | 12460 => 135677
  | 25097 => 712838578377
  | 37614 => 214713226679
  | 48314 => 127187
  | 52219 => 14529
  | 74543 => 87720981
  | 83827 => 39
  | 89913 => 51
  | 92549 => 763327
  | 95798 => 7187
  | 98724 => 23
  | 102103 => 83
  | 102484 => 87
  | 103195 => 3
  | 110601 => 1984050399
  | 110754 => 52021
  | 112204 => 579
  | 134849 => 2347
  | 149134 => 177260993
  | 154729 => 1581
  | 162334 => 27689
  | 179136 => 5843
  | 187194 => 7061
  | 190935 => 69
  | 199544 => 2279676337
  | 207753 => 28338580788851013
  | 212377 => 6941
  | 219545 => 19023
  | 221070 => 1098231
  | 232084 => 8047
  | 235772 => 7040657339783
  | 249954 => 4789
  | 249974 => 16336164164349
  | 256374 => 3
  | 278214 => 13
  | 284361 => 51
  | 300364 => 35971117
  | 312311 => 976809
  | 324791 => 5053068298437
  | 329319 => 331
  | 339530 => 1403
  | 349177 => 2193
  | 350774 => 15226021
  | 362063 => 3
  | 387744 => 21
  | 401184 => 64918439
  | 403122 => 131
  | 413993 => 1594027797
  | 416869 => 37389741
  | 426554 => 1485023
  | 429033 => 88233
  | 451594 => 2639
  | 452942 => 17
  | 459690 => 3
  | 460529 => 305234468133
  | 465132 => 6797
  | 478809 => 99501
  | 485808 => 43
  | 502004 => 643
  | 512488 => 14816161
  | 521427 => 3
  | 523789 => 2125569913
  | 525514 => 26547
  | 533780 => 177
  | 543625 => 1103788563
  | 549647 => 3527678631
  | 552414 => 1109
  | 575039 => 223099827
  | 595826 => 72895343
  | 602824 => 7189
  | 608441 => 51
  | 610826 => 31131769
  | 619050 => 8467
  | 621024 => 5677
  | 625985 => 87
  | 653234 => 23
  | 663284 => 34329
  | 664684 => 3
  | 667131 => 3
  | 673257 => 298238085414921
  | 679164 => 20491171
  | 698310 => 3
  | 699110 => 17
  | 703644 => 71
  | 717790 => 572489
  | 717887 => 250652567
  | 730482 => 679
  | 730543 => 8061
  | 735844 => 19
  | 738073 => 891327
  | 754054 => 1112497576099
  | 762502 => 457
  | 801054 => 21
  | 802889 => 51
  | 804464 => 22454837
  | 815494 => 46163
  | 825287 => 861
  | 830744 => 3
  | 834978 => 8527847
  | 835101 => 723
  | 854874 => 59
  | 860862 => 465785444573
  | 867705 => 4233
  | 868839 => 19401
  | 905229 => 123
  | 905284 => 91
  | 912729 => 4882351
  | 929178 => 23
  | 932521 => 3544143
  | 936930 => 4143
  | 938824 => 66009
  | 939659 => 1205097
  | 955694 => 65469583
  | 956959 => 1576293
  | 970642 => 21953
  | 985880 => 12989
  | 997337 => 6253977
  | _ => 0

private def point (x : Row) (i : ℕ) : Bool :=
  let d := x.d+x.h*i
  decide (1000000 < d ∨ (d,x.m-10,10*x.A) ∈ exceptions) ||
    proper (x.m-10) (10*x.A) d (divisor d)

private def band (x : Row) : Bool :=
  decide (x.m = 2187 ∨ x.m = 2401) ||
   (decide (1000000 < x.d+x.h*20) && (List.range 20).all (point x))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked : rows.all band = true := by decide +kernel

theorem index {x : Row} (hx : x ∈ rows) {d : ℕ}
    (hd : 0 < d) (hf : fits x.m d) : ∃ i, d = x.d+x.h*i := by
  obtain ⟨_,_,_,_,_,_,ht,_,he⟩ := exact_row hx
  have hr := (he d).mp hf
  have h₀ : x.d ≤ d := by
    by_contra! h
    obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' h.le).mp hr.symm
    have hv' : 0 < v := by
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hv
      omega
    have := Nat.le_mul_of_pos_right x.h hv'
    omega
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' h₀).mp hr
  exact ⟨i,by omega⟩

theorem narrow {m d : ℕ} (hm : 2 ≤ m) (hb : m-10 < 10^6)
    (hl : 10*a m < m-10) (hu : m-10 ≤ 100*a m) (hf : fits m d)
    (hd : 0 < d) (he : d ≤ 1000000) (hp : Nat.Prime (term m d)) :
    m = 2187 ∨ m = 2401 ∨ (d,m-10,10*a m) ∈ exceptions := by
  obtain ⟨x,hx,rfl⟩ := lookup hm hl hu hf hb
  obtain ⟨i,rfl⟩ := index hx hd hf
  obtain ⟨_,_,ha,_⟩ := exact_row hx
  have hs := List.all_eq_true.mp checked x hx
  rw [band,Bool.or_eq_true,decide_eq_true_eq] at hs
  rcases hs with h|h
  · exact h.imp_right Or.inl
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  have hi : i < 20 := by
    by_contra! h'
    exact he.not_gt (h.1.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ h') _))
  have ht := List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)
  simp only [point,Bool.or_eq_true,decide_eq_true_eq] at ht
  rw [term,ha] at hp
  rw [ha]
  refine .inr (.inr ?_)
  rcases ht with h₀|h₀
  · exact h₀.resolve_left he.not_gt
  exact (all_composite (h:=0) h₀
    (by rw [powMod_eq _ _ _ _ (by decide),pow_zero]) (by decide) 0 hp).elim

end DecimalFixedPoint.Tiny

