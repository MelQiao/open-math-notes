import FermatSteps

/-! # Prefix 74, indices 256 through 409 -/

namespace DecimalFixedPoint.DecimalFermat

set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 150000

private def cases : List ℕ := [51080, 51677, 54463, 55657, 55856, 58045, 60433, 61229, 62025, 63020, 68791, 73766, 77348, 78542]

private theorem proved : Eliminated 740 2391 cases := by
  unfold cases
  apply add_case
  · decimalWitness 74 2391 51081
  apply add_case
  · decimalWitness 74 2391 51678
  apply add_case
  · decimalWitness 74 2391 54464
  apply add_case
  · decimalWitness 74 2391 55658
  apply add_case
  · decimalWitness 74 2391 55857
  apply add_case
  · decimalWitness 74 2391 58046
  apply add_case
  · decimalWitness 74 2391 60434
  apply add_case
  · decimalWitness 74 2391 61230
  apply add_case
  · decimalWitness 74 2391 62026
  apply add_case
  · decimalWitness 74 2391 63021
  apply add_case
  · decimalWitness 74 2391 68792
  apply add_case
  · decimalWitness 74 2391 73767
  apply add_case
  · decimalWitness 74 2391 77349
  apply add_case
  · decimalWitness 74 2391 78543
  exact done_list _ _

private def factors : List ℕ := [
  0, 287753281, 14777, 0, 35190090247, 73, 84429973, 46283,
  16376108332633, 999139, 10740691091, 20569356131, 5229871, 212357, 620137, 68759,
  4730401, 0, 28628912129953, 345407633, 3647, 1694111, 107129087, 0,
  0, 109, 7, 4263607, 1937, 73, 5743669, 27992909883769,
  2558729747, 693813259, 137293, 0, 93983, 2263, 111353179, 40099,
  12205999, 1789, 226507, 880155191, 7, 73, 17418427, 0,
  50123, 39626011, 7, 0, 394687293611, 70591, 1819, 0,
  679, 75608161, 247, 1923355558703, 0, 24601, 399413, 42945229,
  611, 83253077, 19571, 31, 7, 334559, 6685913, 43783649306849,
  521, 2179, 7, 16718291, 81757, 27959, 3164171, 211,
  7, 712513421, 588196615253, 367436108488207921, 1435002749, 40691879, 119, 655135588207,
  13, 0, 997694251, 6087119057, 8370301043362860792547, 14527, 247, 966298814531051,
  28699889, 54740156329097, 11389, 29, 67645591, 1148801, 98705239877, 562591,
  21581, 2436431, 2817191039, 107, 93287, 6980868661205903273, 329, 139,
  180740802132683, 57756949, 0, 29681, 184739379812687, 73, 398656292567, 2802341,
  740652067, 2351, 917, 1811904811, 512126849, 73, 2287, 899,
  316267, 6359, 164521513, 517717651553, 0, 7957, 119, 82396973,
  19643, 2417551, 0, 211, 7, 73, 843478597, 463,
  997, 774827231, 7, 52907, 271822160634349, 73, 1003, 13919041,
  3401625288811369560283, 23]

private theorem sieve : ∀ i : Fin 154, covered 740 2391 cases
    (136+199*(256+i.val)) (factors[i.val]?.getD 0) = true := by
  decide +kernel

theorem mid74 {t : ℕ} (hl : 256 ≤ t) (ht : t < 410) :
    ¬Nat.Prime ((740*10^(136+199*t)+1)/2391) := by
  have hc := covered_sound (sieve ⟨t-256,by omega⟩) proved
  change ¬Nat.Prime ((740*10^(136+199*(256+(t-256)))+1)/2391) at hc
  rwa [Nat.add_sub_of_le hl] at hc

#print axioms mid74

end DecimalFixedPoint.DecimalFermat
