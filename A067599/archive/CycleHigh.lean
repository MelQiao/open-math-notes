import CycleSplit

/-! # Excluding periods 43 through 59 by a complete divisor check -/

namespace DecimalFixedPoint.ShortCycle

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem no43 : excludes 43 :=
  exclude 43 [3, 3, 173, 1527791, 1963506722254397, 2140992015395526641] (by decide +kernel)

private def part44 := visit (fun b => matchCode b 44) [11, 23, 89, 101, 4093, 8779, 21649, 513239, 1052788969, 1056689261]

private theorem ok44_1 : part44 1=false := by decide +kernel
private theorem ok44_3 : part44 3=false := by decide +kernel
private theorem ok44_9 : part44 9=false := by decide +kernel
private theorem ok44_11 : part44 11=false := by decide +kernel
private theorem ok44_33 : part44 33=false := by decide +kernel
private theorem ok44_99 : part44 99=false := by decide +kernel

theorem no44 : excludes 44 :=
  from_tree 44 [3, 3, 11, 11, 23, 89, 101, 4093, 8779, 21649, 513239, 1052788969, 1056689261] (by decide +kernel)
    (merge (merge (merge ok44_1 ok44_11) (merge ok44_3 ok44_33))
      (merge (merge ok44_3 ok44_33) (merge ok44_9 ok44_99)))

private def part45 := visit (fun b => matchCode b 45) [3, 3, 31, 37, 41, 271, 238681, 333667, 2906161, 4185502830133110721]

private theorem ok45_1 : part45 1=false := by decide +kernel
private theorem ok45_3 : part45 3=false := by decide +kernel
private theorem ok45_9 : part45 9=false := by decide +kernel

theorem no45 : excludes 45 :=
  from_tree 45 [3, 3, 3, 3, 31, 37, 41, 271, 238681, 333667, 2906161, 4185502830133110721] (by decide +kernel)
    (merge (merge ok45_1 ok45_3) (merge ok45_3 ok45_9))

theorem no46 : excludes 46 :=
  exclude 46 [3, 3, 11, 47, 139, 2531, 549797184491917, 11111111111111111111111] (by decide +kernel)

theorem no47 : excludes 47 :=
  exclude 47 [3, 3, 35121409, 316362908763458525001406154038726382279] (by decide +kernel)

private def part48 := visit (fun b => matchCode b 48) [13, 17, 37, 73, 101, 137, 9901, 5882353, 99990001, 9999999900000001]

private theorem ok48_1 : part48 1=false := by decide +kernel
private theorem ok48_3 : part48 3=false := by decide +kernel
private theorem ok48_7 : part48 7=false := by decide +kernel
private theorem ok48_9 : part48 9=false := by decide +kernel
private theorem ok48_11 : part48 11=false := by decide +kernel
private theorem ok48_21 : part48 21=false := by decide +kernel
private theorem ok48_27 : part48 27=false := by decide +kernel
private theorem ok48_33 : part48 33=false := by decide +kernel
private theorem ok48_63 : part48 63=false := by decide +kernel
private theorem ok48_77 : part48 77=false := by decide +kernel
private theorem ok48_99 : part48 99=false := by decide +kernel
private theorem ok48_189 : part48 189=false := by decide +kernel
private theorem ok48_231 : part48 231=false := by decide +kernel
private theorem ok48_297 : part48 297=false := by decide +kernel
private theorem ok48_693 : part48 693=false := by decide +kernel
private theorem ok48_2079 : part48 2079=false := by decide +kernel

theorem no48 : excludes 48 :=
  from_tree 48 [3, 3, 3, 7, 11, 13, 17, 37, 73, 101, 137, 9901, 5882353, 99990001, 9999999900000001] (by decide +kernel)
    (merge (merge (merge (merge (merge ok48_1 ok48_11) (merge ok48_7 ok48_77))
          (merge (merge ok48_3 ok48_33) (merge ok48_21 ok48_231)))
        (merge (merge (merge ok48_3 ok48_33) (merge ok48_21 ok48_231))
          (merge (merge ok48_9 ok48_99) (merge ok48_63 ok48_693))))
      (merge (merge (merge (merge ok48_3 ok48_33) (merge ok48_21 ok48_231))
          (merge (merge ok48_9 ok48_99) (merge ok48_63 ok48_693)))
        (merge (merge (merge ok48_9 ok48_99) (merge ok48_63 ok48_693))
          (merge (merge ok48_27 ok48_297) (merge ok48_189 ok48_2079)))))

theorem no49 : excludes 49 :=
  exclude 49 [3, 3, 239, 4649, 505885997, 1976730144598190963568023014679333] (by decide +kernel)

private def part50 := visit (fun b => matchCode b 50) [11, 41, 251, 271, 5051, 9091, 21401, 25601, 182521213001, 78875943472201]

private theorem ok50_1 : part50 1=false := by decide +kernel
private theorem ok50_3 : part50 3=false := by decide +kernel
private theorem ok50_9 : part50 9=false := by decide +kernel

theorem no50 : excludes 50 :=
  from_tree 50 [3, 3, 11, 41, 251, 271, 5051, 9091, 21401, 25601, 182521213001, 78875943472201] (by decide +kernel)
    (merge (merge ok50_1 ok50_3) (merge ok50_3 ok50_9))

theorem no51 : excludes 51 :=
  exclude 51 [3, 3, 3, 37, 613, 210631, 2071723, 52986961, 5363222357, 13168164561429877] (by decide +kernel)

private def part52 := visit (fun b => matchCode b 52) [3, 11, 53, 79, 101, 521, 859, 265371653, 1058313049, 1900381976777332243781]

private theorem ok52_1 : part52 1=false := by decide +kernel
private theorem ok52_3 : part52 3=false := by decide +kernel

theorem no52 : excludes 52 :=
  from_tree 52 [3, 3, 11, 53, 79, 101, 521, 859, 265371653, 1058313049, 1900381976777332243781] (by decide +kernel)
    (merge ok52_1 ok52_3)

theorem no53 : excludes 53 :=
  exclude 53 [3, 3, 107, 1659431, 1325815267337711173, 47198858799491425660200071] (by decide +kernel)

private def part54 := visit (fun b => matchCode b 54) [11, 13, 19, 37, 757, 52579, 333667, 70541929, 14175966169, 440334654777631]

private theorem ok54_1 : part54 1=false := by decide +kernel
private theorem ok54_3 : part54 3=false := by decide +kernel
private theorem ok54_7 : part54 7=false := by decide +kernel
private theorem ok54_9 : part54 9=false := by decide +kernel
private theorem ok54_21 : part54 21=false := by decide +kernel
private theorem ok54_27 : part54 27=false := by decide +kernel
private theorem ok54_63 : part54 63=false := by decide +kernel
private theorem ok54_81 : part54 81=false := by decide +kernel
private theorem ok54_189 : part54 189=false := by decide +kernel
private theorem ok54_243 : part54 243=false := by decide +kernel
private theorem ok54_567 : part54 567=false := by decide +kernel
private theorem ok54_1701 : part54 1701=false := by decide +kernel

theorem no54 : excludes 54 :=
  from_tree 54 [3, 3, 3, 3, 3, 7, 11, 13, 19, 37, 757, 52579, 333667, 70541929, 14175966169, 440334654777631] (by decide +kernel)
    (merge (merge (merge (merge (merge (merge ok54_1 ok54_7) (merge ok54_3 ok54_21))
            (merge (merge ok54_3 ok54_21) (merge ok54_9 ok54_63)))
          (merge (merge (merge ok54_3 ok54_21) (merge ok54_9 ok54_63))
            (merge (merge ok54_9 ok54_63) (merge ok54_27 ok54_189))))
        (merge (merge (merge (merge ok54_3 ok54_21) (merge ok54_9 ok54_63))
            (merge (merge ok54_9 ok54_63) (merge ok54_27 ok54_189)))
          (merge (merge (merge ok54_9 ok54_63) (merge ok54_27 ok54_189))
            (merge (merge ok54_27 ok54_189) (merge ok54_81 ok54_567)))))
      (merge (merge (merge (merge (merge ok54_3 ok54_21) (merge ok54_9 ok54_63))
            (merge (merge ok54_9 ok54_63) (merge ok54_27 ok54_189)))
          (merge (merge (merge ok54_9 ok54_63) (merge ok54_27 ok54_189))
            (merge (merge ok54_27 ok54_189) (merge ok54_81 ok54_567))))
        (merge (merge (merge (merge ok54_9 ok54_63) (merge ok54_27 ok54_189))
            (merge (merge ok54_27 ok54_189) (merge ok54_81 ok54_567)))
          (merge (merge (merge ok54_27 ok54_189) (merge ok54_81 ok54_567))
            (merge (merge ok54_81 ok54_567) (merge ok54_243 ok54_1701))))))

theorem no55 : excludes 55 :=
  exclude 55 [3, 3, 41, 271, 1321, 21649, 62921, 513239, 83251631, 1300635692678058358830121] (by decide +kernel)

private def part56 := visit (fun b => matchCode b 56) [73, 101, 137, 239, 281, 4649, 7841, 909091, 121499449, 127522001020150503761]

private theorem ok56_1 : part56 1=false := by decide +kernel
private theorem ok56_3 : part56 3=false := by decide +kernel
private theorem ok56_9 : part56 9=false := by decide +kernel
private theorem ok56_11 : part56 11=false := by decide +kernel
private theorem ok56_29 : part56 29=false := by decide +kernel
private theorem ok56_33 : part56 33=false := by decide +kernel
private theorem ok56_87 : part56 87=false := by decide +kernel
private theorem ok56_99 : part56 99=false := by decide +kernel
private theorem ok56_261 : part56 261=false := by decide +kernel
private theorem ok56_319 : part56 319=false := by decide +kernel
private theorem ok56_957 : part56 957=false := by decide +kernel
private theorem ok56_2871 : part56 2871=false := by decide +kernel

theorem no56 : excludes 56 :=
  from_tree 56 [3, 3, 11, 29, 73, 101, 137, 239, 281, 4649, 7841, 909091, 121499449, 127522001020150503761] (by decide +kernel)
    (merge (merge (merge (merge ok56_1 ok56_29) (merge ok56_11 ok56_319))
        (merge (merge ok56_3 ok56_87) (merge ok56_33 ok56_957)))
      (merge (merge (merge ok56_3 ok56_87) (merge ok56_33 ok56_957))
        (merge (merge ok56_9 ok56_261) (merge ok56_99 ok56_2871))))

theorem no57 : excludes 57 :=
  exclude 57 [3, 3, 3, 37, 21319, 10749631, 1111111111111111111, 3931123022305129377976519] (by decide +kernel)

theorem no58 : excludes 58 :=
  exclude 58 [3, 3, 11, 59, 3191, 16763, 43037, 62003, 77843839397, 154083204930662557781201849] (by decide +kernel)

theorem no59 : excludes 59 :=
  exclude 59 [3, 3, 2559647034361, 4340876285657460212144534289928559826755746751] (by decide +kernel)

end DecimalFixedPoint.ShortCycle
