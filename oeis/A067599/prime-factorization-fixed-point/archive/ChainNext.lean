import FermatChunks

/-! # Prefix 74, indices 578 through 669 -/

namespace DecimalFixedPoint.DecimalFermat

set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 180000

private def cases : List ℕ := [116153, 122521, 127297]

private theorem test116153 : ¬Nat.Prime ((740*10^116153+1)/2391) := by
  serialWitness 74 2391 116154

private theorem test122521 : ¬Nat.Prime ((740*10^122521+1)/2391) := by
  serialWitness 74 2391 122522

private theorem test127297 : ¬Nat.Prime ((740*10^127297+1)/2391) := by
  serialWitness 74 2391 127298

private theorem proved : Eliminated 740 2391 cases := by
  unfold cases
  apply add_case test116153
  apply add_case test122521
  apply add_case test127297
  exact done_list _ _

private def factors : List ℕ := [
  1172209727, 29, 8791, 1967423, 119, 0, 138630111217, 28249988086501,
  81904007, 65985490289, 3647, 118899388823, 950950798603862719, 1247947, 202451, 178417493,
  6839, 1096399, 3196141, 10147, 109028089, 66192233938783, 6210766744483, 25603,
  16549, 14083991, 53401, 1678927, 34951, 667, 70190107, 126014308260538003,
  1701611, 212199993253, 401303, 128575411, 221, 0, 485098308203, 48386347,
  43379, 176541037, 247, 35551, 2778411758369148179, 31, 7038960332201, 1627,
  1079, 727, 121319037306241, 500810441, 50379323183, 967, 32071, 185167,
  3203587, 409973, 30590077, 60517, 59180953, 0, 191207, 1187,
  329, 9852906029143, 13, 73, 116872501, 48791033, 121723, 1909109,
  13, 30337, 23259715559, 458341231, 7, 9132671, 247, 27634991,
  103903, 24679987, 7, 5303652817579, 73151, 29, 81463, 155929,
  1202270540427383, 83, 621377703847693, 17009]

private theorem sieve : ∀ i : Fin 92, covered 740 2391 cases
    (136+199*(578+i.val)) (factors[i.val]?.getD 0) = true := by
  decide +kernel

theorem chainNext {t : ℕ} (hl : 578 ≤ t) (ht : t < 670) :
    ¬Nat.Prime ((740*10^(136+199*t)+1)/2391) := by
  have hc := covered_sound (sieve ⟨t-578,by omega⟩) proved
  change ¬Nat.Prime ((740*10^(136+199*(578+(t-578)))+1)/2391) at hc
  rwa [Nat.add_sub_of_le hl] at hc

#print axioms chainNext

end DecimalFixedPoint.DecimalFermat
