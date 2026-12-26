import FermatSteps

/-! # Divisors and Fermat cases for the prefix 37 -/

namespace DecimalFixedPoint.DecimalFermat

set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def cases37 : List ℕ := [666, 12756, 14616, 26706, 34146, 42516]

private theorem proved37 : Eliminated 370 2177 cases37 := by
  unfold cases37
  apply add_case
  · decimalWitness 37 2177 667
  apply add_case
  · decimalWitness 37 2177 12757
  apply add_case
  · decimalWitness 37 2177 14617
  apply add_case
  · decimalWitness 37 2177 26707
  apply add_case
  · decimalWitness 37 2177 34147
  apply add_case
  · decimalWitness 37 2177 42517
  exact done_list _ _

private def factors37 : List ℕ := [
  0, 31784747, 249328218647, 103463, 82123913, 147985739237, 17163722909, 357350963,
  199, 3899635716437, 367, 2222837, 522893, 0, 32016092359, 0,
  7379, 31399, 450305689, 1819937, 468457303427983, 53307887, 97, 126229,
  113, 29597, 7, 360949, 0, 790566403129, 130129451, 241793,
  19229129, 6307, 33851, 45812083, 0, 1237, 105581687, 20940208403,
  7, 585259, 1615373, 625693697, 227, 0, 53, 94838611,
  12441230003893, 493, 41579, 69608083, 30600853, 523, 110304229, 21928661,
  18469962991474352069, 9535854820297369061, 7873, 1520411, 3473764841, 1841, 888355883, 29,
  29884177, 1853, 306139, 9051270563, 170199566033, 14941689942005467, 830944507243, 11566739,
  53, 17, 735456041, 1340129, 698473, 29, 391080671, 216906127,
  113, 736556608933, 7, 23087486309, 173, 2271914059, 97]


private theorem sieve37 : ∀ i : Fin 87, covered 370 2177 cases37
    (666+930*i.val) (factors37[i.val]?.getD 0) = true := by
  decide +kernel

theorem fail37 {t : ℕ} (ht : t < 87) :
    ¬Nat.Prime ((370*10^(666+930*t)+1)/2177) :=
  covered_sound (sieve37 ⟨t,ht⟩) proved37

#print axioms fail37

end DecimalFixedPoint.DecimalFermat
