import CycleSplit

/-! # Excluding periods 30 through 41 by a complete divisor check -/

namespace DecimalFixedPoint.ShortCycle

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part30 := visit (fun b => matchCode b 30) [13, 31, 37, 41, 211, 241, 271, 2161, 9091, 2906161]

private theorem ok30_1 : part30 1=false := by decide +kernel
private theorem ok30_3 : part30 3=false := by decide +kernel
private theorem ok30_7 : part30 7=false := by decide +kernel
private theorem ok30_9 : part30 9=false := by decide +kernel
private theorem ok30_11 : part30 11=false := by decide +kernel
private theorem ok30_21 : part30 21=false := by decide +kernel
private theorem ok30_27 : part30 27=false := by decide +kernel
private theorem ok30_33 : part30 33=false := by decide +kernel
private theorem ok30_63 : part30 63=false := by decide +kernel
private theorem ok30_77 : part30 77=false := by decide +kernel
private theorem ok30_99 : part30 99=false := by decide +kernel
private theorem ok30_189 : part30 189=false := by decide +kernel
private theorem ok30_231 : part30 231=false := by decide +kernel
private theorem ok30_297 : part30 297=false := by decide +kernel
private theorem ok30_693 : part30 693=false := by decide +kernel
private theorem ok30_2079 : part30 2079=false := by decide +kernel

theorem no30 : excludes 30 :=
  from_tree 30 [3, 3, 3, 7, 11, 13, 31, 37, 41, 211, 241, 271, 2161, 9091, 2906161] (by decide +kernel)
    (merge (merge (merge (merge (merge ok30_1 ok30_11) (merge ok30_7 ok30_77))
          (merge (merge ok30_3 ok30_33) (merge ok30_21 ok30_231)))
        (merge (merge (merge ok30_3 ok30_33) (merge ok30_21 ok30_231))
          (merge (merge ok30_9 ok30_99) (merge ok30_63 ok30_693))))
      (merge (merge (merge (merge ok30_3 ok30_33) (merge ok30_21 ok30_231))
          (merge (merge ok30_9 ok30_99) (merge ok30_63 ok30_693)))
        (merge (merge (merge ok30_9 ok30_99) (merge ok30_63 ok30_693))
          (merge (merge ok30_27 ok30_297) (merge ok30_189 ok30_2079)))))

theorem no31 : excludes 31 :=
  exclude 31 [3, 3, 2791, 6943319, 57336415063790604359] (by decide +kernel)

private def part32 := visit (fun b => matchCode b 32) [17, 73, 101, 137, 353, 449, 641, 1409, 69857, 5882353]

private theorem ok32_1 : part32 1=false := by decide +kernel
private theorem ok32_3 : part32 3=false := by decide +kernel
private theorem ok32_9 : part32 9=false := by decide +kernel
private theorem ok32_11 : part32 11=false := by decide +kernel
private theorem ok32_33 : part32 33=false := by decide +kernel
private theorem ok32_99 : part32 99=false := by decide +kernel

theorem no32 : excludes 32 :=
  from_tree 32 [3, 3, 11, 17, 73, 101, 137, 353, 449, 641, 1409, 69857, 5882353] (by decide +kernel)
    (merge (merge (merge ok32_1 ok32_11) (merge ok32_3 ok32_33))
      (merge (merge ok32_3 ok32_33) (merge ok32_9 ok32_99)))

theorem no33 : excludes 33 :=
  exclude 33 [3, 3, 3, 37, 67, 21649, 513239, 1344628210313298373] (by decide +kernel)

theorem no34 : excludes 34 :=
  exclude 34 [3, 3, 11, 103, 4013, 2071723, 5363222357, 21993833369] (by decide +kernel)

theorem no35 : excludes 35 :=
  exclude 35 [3, 3, 41, 71, 239, 271, 4649, 123551, 102598800232111471] (by decide +kernel)

private def part36 := visit (fun b => matchCode b 36) [7, 11, 13, 19, 37, 101, 9901, 52579, 333667, 999999000001]

private theorem ok36_1 : part36 1=false := by decide +kernel
private theorem ok36_3 : part36 3=false := by decide +kernel
private theorem ok36_9 : part36 9=false := by decide +kernel
private theorem ok36_27 : part36 27=false := by decide +kernel
private theorem ok36_81 : part36 81=false := by decide +kernel

theorem no36 : excludes 36 :=
  from_tree 36 [3, 3, 3, 3, 7, 11, 13, 19, 37, 101, 9901, 52579, 333667, 999999000001] (by decide +kernel)
    (merge (merge (merge (merge ok36_1 ok36_3) (merge ok36_3 ok36_9))
        (merge (merge ok36_3 ok36_9) (merge ok36_9 ok36_27)))
      (merge (merge (merge ok36_3 ok36_9) (merge ok36_9 ok36_27))
        (merge (merge ok36_9 ok36_27) (merge ok36_27 ok36_81))))

theorem no37 : excludes 37 :=
  exclude 37 [3, 3, 2028119, 247629013, 2212394296770203368013] (by decide +kernel)

theorem no38 : excludes 38 :=
  exclude 38 [3, 3, 11, 909090909090909091, 1111111111111111111] (by decide +kernel)

theorem no39 : excludes 39 :=
  exclude 39 [3, 3, 3, 37, 53, 79, 265371653, 900900900900990990990991] (by decide +kernel)

private def part40 := visit (fun b => matchCode b 40) [41, 73, 101, 137, 271, 3541, 9091, 27961, 1676321, 5964848081]

private theorem ok40_1 : part40 1=false := by decide +kernel
private theorem ok40_3 : part40 3=false := by decide +kernel
private theorem ok40_9 : part40 9=false := by decide +kernel
private theorem ok40_11 : part40 11=false := by decide +kernel
private theorem ok40_33 : part40 33=false := by decide +kernel
private theorem ok40_99 : part40 99=false := by decide +kernel

theorem no40 : excludes 40 :=
  from_tree 40 [3, 3, 11, 41, 73, 101, 137, 271, 3541, 9091, 27961, 1676321, 5964848081] (by decide +kernel)
    (merge (merge (merge ok40_1 ok40_11) (merge ok40_3 ok40_33))
      (merge (merge ok40_3 ok40_33) (merge ok40_9 ok40_99)))

theorem no41 : excludes 41 :=
  exclude 41 [3, 3, 83, 1231, 538987, 201763709900322803748657942361] (by decide +kernel)

end DecimalFixedPoint.ShortCycle
