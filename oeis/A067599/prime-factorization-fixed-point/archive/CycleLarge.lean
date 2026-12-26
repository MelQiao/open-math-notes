import CycleSplit

/-! # Excluding periods 42 through 42 by a complete divisor check -/

namespace DecimalFixedPoint.ShortCycle

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part42 := visit (fun b => matchCode b 42) [37, 43, 127, 239, 1933, 2689, 4649, 459691, 909091, 10838689]

private theorem ok42_1 : part42 1=false := by decide +kernel
private theorem ok42_3 : part42 3=false := by decide +kernel
private theorem ok42_7 : part42 7=false := by decide +kernel
private theorem ok42_9 : part42 9=false := by decide +kernel
private theorem ok42_11 : part42 11=false := by decide +kernel
private theorem ok42_13 : part42 13=false := by decide +kernel
private theorem ok42_21 : part42 21=false := by decide +kernel
private theorem ok42_27 : part42 27=false := by decide +kernel
private theorem ok42_33 : part42 33=false := by decide +kernel
private theorem ok42_39 : part42 39=false := by decide +kernel
private theorem ok42_49 : part42 49=false := by decide +kernel
private theorem ok42_63 : part42 63=false := by decide +kernel
private theorem ok42_77 : part42 77=false := by decide +kernel
private theorem ok42_91 : part42 91=false := by decide +kernel
private theorem ok42_99 : part42 99=false := by decide +kernel
private theorem ok42_117 : part42 117=false := by decide +kernel
private theorem ok42_143 : part42 143=false := by decide +kernel
private theorem ok42_147 : part42 147=false := by decide +kernel
private theorem ok42_189 : part42 189=false := by decide +kernel
private theorem ok42_231 : part42 231=false := by decide +kernel
private theorem ok42_273 : part42 273=false := by decide +kernel
private theorem ok42_297 : part42 297=false := by decide +kernel
private theorem ok42_351 : part42 351=false := by decide +kernel
private theorem ok42_429 : part42 429=false := by decide +kernel
private theorem ok42_441 : part42 441=false := by decide +kernel
private theorem ok42_539 : part42 539=false := by decide +kernel
private theorem ok42_637 : part42 637=false := by decide +kernel
private theorem ok42_693 : part42 693=false := by decide +kernel
private theorem ok42_819 : part42 819=false := by decide +kernel
private theorem ok42_1001 : part42 1001=false := by decide +kernel
private theorem ok42_1287 : part42 1287=false := by decide +kernel
private theorem ok42_1323 : part42 1323=false := by decide +kernel
private theorem ok42_1617 : part42 1617=false := by decide +kernel
private theorem ok42_1911 : part42 1911=false := by decide +kernel
private theorem ok42_2079 : part42 2079=false := by decide +kernel
private theorem ok42_2457 : part42 2457=false := by decide +kernel
private theorem ok42_3003 : part42 3003=false := by decide +kernel
private theorem ok42_3861 : part42 3861=false := by decide +kernel
private theorem ok42_4851 : part42 4851=false := by decide +kernel
private theorem ok42_5733 : part42 5733=false := by decide +kernel
private theorem ok42_7007 : part42 7007=false := by decide +kernel
private theorem ok42_9009 : part42 9009=false := by decide +kernel
private theorem ok42_14553 : part42 14553=false := by decide +kernel
private theorem ok42_17199 : part42 17199=false := by decide +kernel
private theorem ok42_21021 : part42 21021=false := by decide +kernel
private theorem ok42_27027 : part42 27027=false := by decide +kernel
private theorem ok42_63063 : part42 63063=false := by decide +kernel
private theorem ok42_189189 : part42 189189=false := by decide +kernel

theorem no42 : excludes 42 :=
  from_tree 42 [3, 3, 3, 7, 7, 11, 13, 37, 43, 127, 239, 1933, 2689, 4649, 459691, 909091, 10838689] (by decide +kernel)
    (merge (merge (merge (merge (merge (merge (merge ok42_1 ok42_13) (merge ok42_11 ok42_143))
              (merge (merge ok42_7 ok42_91) (merge ok42_77 ok42_1001)))
            (merge (merge (merge ok42_7 ok42_91) (merge ok42_77 ok42_1001))
              (merge (merge ok42_49 ok42_637) (merge ok42_539 ok42_7007))))
          (merge (merge (merge (merge ok42_3 ok42_39) (merge ok42_33 ok42_429))
              (merge (merge ok42_21 ok42_273) (merge ok42_231 ok42_3003)))
            (merge (merge (merge ok42_21 ok42_273) (merge ok42_231 ok42_3003))
              (merge (merge ok42_147 ok42_1911) (merge ok42_1617 ok42_21021)))))
        (merge (merge (merge (merge (merge ok42_3 ok42_39) (merge ok42_33 ok42_429))
              (merge (merge ok42_21 ok42_273) (merge ok42_231 ok42_3003)))
            (merge (merge (merge ok42_21 ok42_273) (merge ok42_231 ok42_3003))
              (merge (merge ok42_147 ok42_1911) (merge ok42_1617 ok42_21021))))
          (merge (merge (merge (merge ok42_9 ok42_117) (merge ok42_99 ok42_1287))
              (merge (merge ok42_63 ok42_819) (merge ok42_693 ok42_9009)))
            (merge (merge (merge ok42_63 ok42_819) (merge ok42_693 ok42_9009))
              (merge (merge ok42_441 ok42_5733) (merge ok42_4851 ok42_63063))))))
      (merge (merge (merge (merge (merge (merge ok42_3 ok42_39) (merge ok42_33 ok42_429))
              (merge (merge ok42_21 ok42_273) (merge ok42_231 ok42_3003)))
            (merge (merge (merge ok42_21 ok42_273) (merge ok42_231 ok42_3003))
              (merge (merge ok42_147 ok42_1911) (merge ok42_1617 ok42_21021))))
          (merge (merge (merge (merge ok42_9 ok42_117) (merge ok42_99 ok42_1287))
              (merge (merge ok42_63 ok42_819) (merge ok42_693 ok42_9009)))
            (merge (merge (merge ok42_63 ok42_819) (merge ok42_693 ok42_9009))
              (merge (merge ok42_441 ok42_5733) (merge ok42_4851 ok42_63063)))))
        (merge (merge (merge (merge (merge ok42_9 ok42_117) (merge ok42_99 ok42_1287))
              (merge (merge ok42_63 ok42_819) (merge ok42_693 ok42_9009)))
            (merge (merge (merge ok42_63 ok42_819) (merge ok42_693 ok42_9009))
              (merge (merge ok42_441 ok42_5733) (merge ok42_4851 ok42_63063))))
          (merge (merge (merge (merge ok42_27 ok42_351) (merge ok42_297 ok42_3861))
              (merge (merge ok42_189 ok42_2457) (merge ok42_2079 ok42_27027)))
            (merge (merge (merge ok42_189 ok42_2457) (merge ok42_2079 ok42_27027))
              (merge (merge ok42_1323 ok42_17199) (merge ok42_14553 ok42_189189)))))))

end DecimalFixedPoint.ShortCycle
