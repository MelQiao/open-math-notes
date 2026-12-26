import FermatSteps

/-! # Prefix 74, indices 410 through 512 -/

namespace DecimalFixedPoint.DecimalFermat

set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 150000

private def cases : List ℕ := [85706, 86701, 89487, 92870, 93865, 95855, 97049, 97646, 99437]

private theorem proved : Eliminated 740 2391 cases := by
  unfold cases
  apply add_case
  · decimalWitness 74 2391 85707
  apply add_case
  · decimalWitness 74 2391 86702
  apply add_case
  · decimalWitness 74 2391 89488
  apply add_case
  · decimalWitness 74 2391 92871
  apply add_case
  · decimalWitness 74 2391 93866
  apply add_case
  · decimalWitness 74 2391 95856
  apply add_case
  · decimalWitness 74 2391 97050
  apply add_case
  · decimalWitness 74 2391 97647
  apply add_case
  · decimalWitness 74 2391 99438
  exact done_list _ _

private def factors : List ℕ := [
  13, 60349, 88313, 302685933377, 39977, 2161959545477, 89445473, 116353,
  798288541, 226689326632103, 111349, 6059, 4199, 571, 4399867, 272401,
  7, 26884369, 122579307018709489, 73, 0, 848274719213, 543403, 724296707,
  13, 0, 3779, 1139603, 119, 29, 453886459, 2123741,
  46138590621281, 31, 1561, 66875227, 13, 2099, 199, 0,
  505787479183, 37389263, 1976819, 1321373, 3006627568874685407, 159604409, 37121, 147628681894679,
  3094599521, 310761049, 85201, 2658782512031, 581, 496997, 767, 172101079,
  0, 1769, 10729439, 113049832115527, 17308923983, 0, 51946087, 31,
  7441, 2386533225887897, 3986783300513, 67087, 117319, 11275367, 17356087, 0,
  41821, 4019923, 521, 15403, 119, 0, 9350809, 153222913,
  0, 991927, 1039037951, 73, 142519, 3665791777, 111032881, 2507,
  15178961, 0, 13, 73, 1239884159117, 3196457200073, 31913, 20877377579,
  3013517, 853, 131, 73, 2945786188597, 72806729, 4134138541]

private theorem sieve : ∀ i : Fin 103, covered 740 2391 cases
    (136+199*(410+i.val)) (factors[i.val]?.getD 0) = true := by
  decide +kernel

theorem more74 {t : ℕ} (hl : 410 ≤ t) (ht : t < 513) :
    ¬Nat.Prime ((740*10^(136+199*t)+1)/2391) := by
  have hc := covered_sound (sieve ⟨t-410,by omega⟩) proved
  change ¬Nat.Prime ((740*10^(136+199*(410+(t-410)))+1)/2391) at hc
  rwa [Nat.add_sub_of_le hl] at hc

#print axioms more74

end DecimalFixedPoint.DecimalFermat
