import FermatSteps

/-! # Divisors and Fermat cases for the prefix 74 -/

namespace DecimalFixedPoint.DecimalFermat

set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def cases74 : List ℕ := [733, 3519, 5708, 6902, 9290, 10285, 18842, 24812, 32573, 35757, 41727, 44513, 44911, 47498, 49687]

private theorem proved74 : Eliminated 740 2391 cases74 := by
  unfold cases74
  apply add_case
  · decimalWitness 74 2391 734
  apply add_case
  · decimalWitness 74 2391 3520
  apply add_case
  · decimalWitness 74 2391 5709
  apply add_case
  · decimalWitness 74 2391 6903
  apply add_case
  · decimalWitness 74 2391 9291
  apply add_case
  · decimalWitness 74 2391 10286
  apply add_case
  · decimalWitness 74 2391 18843
  apply add_case
  · decimalWitness 74 2391 24813
  apply add_case
  · decimalWitness 74 2391 32574
  apply add_case
  · decimalWitness 74 2391 35758
  apply add_case
  · decimalWitness 74 2391 41728
  apply add_case
  · decimalWitness 74 2391 44514
  apply add_case
  · decimalWitness 74 2391 44912
  apply add_case
  · decimalWitness 74 2391 47499
  apply add_case
  · decimalWitness 74 2391 49688
  exact done_list _ _

private def factors74 : List ℕ := [
  7, 1550449, 13, 0, 631, 73, 7, 167,
  13, 16328586722251, 59513, 83, 7, 23, 13, 2333,
  521, 0, 7, 29, 13, 73, 17, 31,
  7, 1009, 13, 55717, 0, 73, 7, 104306651,
  13, 11317, 0, 23, 7, 73, 13, 379,
  78794707, 67, 7, 4157, 13, 73, 0, 29,
  7, 659, 13, 0, 83, 31, 7, 619,
  13, 23, 59, 4049, 7, 73, 13, 2043101,
  1571, 109, 7, 68443, 13, 73, 17, 1193,
  7, 2423, 13, 29, 3947, 73, 7, 23,
  13, 853, 5791, 31, 7, 73, 13, 10103,
  3355428911, 21031, 7, 139, 13, 73, 0, 211,
  7, 3233809, 13, 1879, 263, 23, 7, 29,
  13, 326609, 21186553, 61, 7, 73, 13, 307,
  179, 31, 7, 10534549, 13, 73, 17, 218371,
  7, 20507, 13, 23, 0, 73, 7, 277,
  13, 272179, 499, 29, 7, 73, 13, 487,
  47, 139, 7, 2676031, 13, 73, 4831907, 31,
  7, 23, 13, 22619, 857, 73, 7, 107,
  13, 1901, 653, 211, 7, 73, 13, 29,
  269, 363361, 7, 0, 13, 73, 17, 23,
  7, 2819, 13, 5119229, 521, 31, 7, 83,
  13, 7591, 181, 0, 7, 73, 13, 139,
  1454472001, 211, 7, 29, 13, 23, 424286647, 321469,
  7, 4680563, 13, 6718919, 277, 73, 7, 1714861,
  13, 6277, 264680981, 31, 7, 73, 13, 2277629,
  402847, 0, 7, 23, 13, 73, 17, 29,
  7, 7159, 13, 761, 914145857, 73, 7, 0,
  13, 0, 113, 61, 7, 73, 13, 389,
  59, 23, 7, 68909927, 13, 73, 0, 67,
  7, 72035869, 13, 29, 16619, 73, 7, 1110032411,
  13, 0, 199, 52163, 7, 3665111, 55757, 567409896707]


private theorem sieve74 : ∀ i : Fin 256, covered 740 2391 cases74
    (136+199*i.val) (factors74[i.val]?.getD 0) = true := by
  decide +kernel

theorem fail74 {t : ℕ} (ht : t < 256) :
    ¬Nat.Prime ((740*10^(136+199*t)+1)/2391) :=
  covered_sound (sieve74 ⟨t,ht⟩) proved74

#print axioms fail74

end DecimalFixedPoint.DecimalFermat
