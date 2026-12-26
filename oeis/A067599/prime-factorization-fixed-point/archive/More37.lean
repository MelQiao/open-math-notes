import FermatSteps

/-! # Prefix 37, indices 87 through 122 -/

namespace DecimalFixedPoint.DecimalFermat

set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 150000

private def cases : List ℕ := [81576, 84366, 86226, 89016, 93666, 99246]

private theorem proved : Eliminated 370 2177 cases := by
  unfold cases
  apply add_case
  · decimalWitness 37 2177 81577
  apply add_case
  · decimalWitness 37 2177 84367
  apply add_case
  · decimalWitness 37 2177 86227
  apply add_case
  · decimalWitness 37 2177 89017
  apply add_case
  · decimalWitness 37 2177 93667
  apply add_case
  · decimalWitness 37 2177 99247
  exact done_list _ _

private def factors : List ℕ := [
  0, 145459924174373, 119, 0, 29, 0, 10338575020567, 157,
  0, 7, 17, 2057278440709, 5927551537, 0, 48068041781, 859517,
  603006201918547, 7452707, 493, 0, 74799522403, 47, 812528377, 7,
  53, 14621, 1690751647777, 5054113, 24769501399637, 1511, 10913, 97,
  3161, 157, 17, 3389]

private theorem sieve : ∀ i : Fin 36, covered 370 2177 cases
    (666+930*(87+i.val)) (factors[i.val]?.getD 0) = true := by
  decide +kernel

theorem more37 {t : ℕ} (hl : 87 ≤ t) (ht : t < 123) :
    ¬Nat.Prime ((370*10^(666+930*t)+1)/2177) := by
  have hc := covered_sound (sieve ⟨t-87,by omega⟩) proved
  change ¬Nat.Prime ((370*10^(666+930*(87+(t-87)))+1)/2177) at hc
  rwa [Nat.add_sub_of_le hl] at hc

#print axioms more37

end DecimalFixedPoint.DecimalFermat
