import TriMath
import Progression

/-! # Certificates for the short cofactors -/

namespace DecimalFixedPoint.Tiny

open OeisA67599 Progression Tri

structure Row where
  m : ℕ
  A : ℕ
  d : ℕ
  h : ℕ
  factors : List ℕ

def rows : List Row := [
  ⟨2187,37,666,930,[2, 3, 5, 31]⟩,
  ⟨2401,74,136,199,[199]⟩,
  ⟨50421,3175,48314,50410,[2, 5, 71, 71]⟩,
  ⟨64827,3374,25097,64816,[2, 2, 2, 2, 4051]⟩,
  ⟨83349,3573,12460,83338,[2, 41669]⟩,
  ⟨137781,3971,112204,137770,[2, 5, 23, 599]⟩,
  ⟨194481,3474,37614,97235,[5, 19447]⟩,
  ⟨250047,3673,110754,125018,[2, 17, 3677]⟩,
  ⟨390963,31194,339530,390952,[2, 2, 2, 48869]⟩,
  ⟨408321,34712,52219,204155,[5, 7, 19, 307]⟩,
  ⟨439587,38671,278214,439576,[2, 2, 2, 23, 2389]⟩,
  ⟨455877,32373,187194,215928,[2, 2, 2, 3, 3, 2999]⟩,
  ⟨465831,38711,83827,465820,[2, 2, 5, 23291]⟩,
  ⟨478953,38731,102103,478942,[2, 101, 2371]⟩,
  ⟨483153,31115,221070,238620,[2, 2, 3, 5, 41, 97]⟩,
  ⟨505521,34792,212377,252755,[5, 50551]⟩,
  ⟨536787,35472,162334,536776,[2, 2, 2, 229, 293]⟩,
  ⟨555579,34193,190935,238098,[2, 3, 7, 5669]⟩,
  ⟨583929,38891,74543,250248,[2, 2, 2, 3, 10427]⟩,
  ⟨632043,37172,103195,104558,[2, 23, 2273]⟩,
  ⟨636417,38971,452942,636406,[2, 318203]⟩,
  ⟨728271,39371,102484,728260,[2, 2, 5, 13, 2801]⟩,
  ⟨846369,39431,110601,423179,[423179]⟩,
  ⟨904203,35612,362063,904192,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 883]⟩,
  ⟨998001,36372,92549,498995,[5, 7, 53, 269]⟩]

def certificate (m : ℕ) : ℕ × ℕ :=
  (bif Nat.ble m 385641 then (bif Nat.beq m 385641 then (38563,1) else (bif Nat.ble m 109561 then (bif Nat.beq m 109561 then (4134,1) else (bif Nat.ble m 36481 then (bif Nat.beq m 36481 then (2026,1) else (bif Nat.ble m 17161 then (bif Nat.beq m 17161 then (1429,1) else (bif Nat.ble m 10609 then (bif Nat.beq m 10609 then (1766,1) else (bif Nat.ble m 4913 then (bif Nat.beq m 4913 then (1634,1) else (bif Nat.ble m 1331 then (bif Nat.beq m 1331 then (55,1) else (bif Nat.ble m 729 then (bif Nat.beq m 729 then (359,1) else (0,0)) else
    (0,0))) else
    (bif Nat.ble m 2197 then (bif Nat.beq m 2197 then (243,1) else (0,0)) else
    (0,0)))) else
    (bif Nat.ble m 10201 then (bif Nat.beq m 10201 then (273,1) else (bif Nat.ble m 6859 then (bif Nat.beq m 6859 then (380,1) else (0,0)) else
    (0,0))) else
    (0,0)))) else
    (bif Nat.ble m 12167 then (bif Nat.beq m 12167 then (2026,1) else (bif Nat.ble m 11881 then (bif Nat.beq m 11881 then (659,1) else (bif Nat.ble m 11449 then (bif Nat.beq m 11449 then (15,1) else (0,0)) else
    (0,0))) else
    (0,0))) else
    (bif Nat.ble m 16129 then (bif Nat.beq m 16129 then (99,1) else (bif Nat.ble m 12769 then (bif Nat.beq m 12769 then (1063,1) else (0,0)) else
    (0,0))) else
    (0,0))))) else
    (bif Nat.ble m 26569 then (bif Nat.beq m 26569 then (678,1) else (bif Nat.ble m 22801 then (bif Nat.beq m 22801 then (1855,1) else (bif Nat.ble m 19321 then (bif Nat.beq m 19321 then (390,1) else (bif Nat.ble m 18769 then (bif Nat.beq m 18769 then (78,1) else (0,0)) else
    (0,0))) else
    (bif Nat.ble m 22201 then (bif Nat.beq m 22201 then (213,4) else (0,0)) else
    (0,0)))) else
    (bif Nat.ble m 24649 then (bif Nat.beq m 24649 then (1995,1) else (bif Nat.ble m 24389 then (bif Nat.beq m 24389 then (8126,1) else (0,0)) else
    (0,0))) else
    (0,0)))) else
    (bif Nat.ble m 29929 then (bif Nat.beq m 29929 then (554,1) else (bif Nat.ble m 29791 then (bif Nat.beq m 29791 then (3306,1) else (bif Nat.ble m 27889 then (bif Nat.beq m 27889 then (2323,1) else (0,0)) else
    (0,0))) else
    (0,0))) else
    (bif Nat.ble m 32761 then (bif Nat.beq m 32761 then (606,1) else (bif Nat.ble m 32041 then (bif Nat.beq m 32041 then (1779,1) else (0,0)) else
    (0,0))) else
    (0,0)))))) else
    (bif Nat.ble m 66049 then (bif Nat.beq m 66049 then (5503,1) else (bif Nat.ble m 51529 then (bif Nat.beq m 51529 then (165,2) else (bif Nat.ble m 44521 then (bif Nat.beq m 44521 then (600,1) else (bif Nat.ble m 38809 then (bif Nat.beq m 38809 then (2151,1) else (bif Nat.ble m 37249 then (bif Nat.beq m 37249 then (6206,1) else (0,0)) else
    (0,0))) else
    (bif Nat.ble m 39601 then (bif Nat.beq m 39601 then (533,1) else (0,0)) else
    (0,0)))) else
    (bif Nat.ble m 49729 then (bif Nat.beq m 49729 then (8286,1) else (bif Nat.ble m 45927 then (bif Nat.beq m 45927 then (48,1) else (0,0)) else
    (0,0))) else
    (0,0)))) else
    (bif Nat.ble m 57121 then (bif Nat.beq m 57121 then (4759,2) else (bif Nat.ble m 54289 then (bif Nat.beq m 54289 then (81,1) else (bif Nat.ble m 52441 then (bif Nat.beq m 52441 then (8738,1) else (0,0)) else
    (0,0))) else
    (0,0))) else
    (bif Nat.ble m 63001 then (bif Nat.beq m 63001 then (1749,1) else (bif Nat.ble m 58081 then (bif Nat.beq m 58081 then (744,1) else (0,0)) else
    (0,0))) else
    (0,0))))) else
    (bif Nat.ble m 85849 then (bif Nat.beq m 85849 then (210,1) else (bif Nat.ble m 76729 then (bif Nat.beq m 76729 then (371,1) else (bif Nat.ble m 72361 then (bif Nat.beq m 72361 then (4019,1) else (bif Nat.ble m 69169 then (bif Nat.beq m 69169 then (1921,1) else (0,0)) else
    (0,0))) else
    (bif Nat.ble m 73441 then (bif Nat.beq m 73441 then (495,1) else (0,0)) else
    (0,0)))) else
    (bif Nat.ble m 80089 then (bif Nat.beq m 80089 then (6673,1) else (bif Nat.ble m 78961 then (bif Nat.beq m 78961 then (1462,1) else (0,0)) else
    (0,0))) else
    (0,0)))) else
    (bif Nat.ble m 97969 then (bif Nat.beq m 97969 then (5442,1) else (bif Nat.ble m 96721 then (bif Nat.beq m 96721 then (8059,2) else (bif Nat.ble m 94249 then (bif Nat.beq m 94249 then (141,1) else (0,0)) else
    (0,0))) else
    (0,0))) else
    (bif Nat.ble m 107163 then (bif Nat.beq m 107163 then (26445,2) else (bif Nat.ble m 100489 then (bif Nat.beq m 100489 then (16746,1) else (0,0)) else
    (0,0))) else
    (0,0))))))) else
    (bif Nat.ble m 229441 then (bif Nat.beq m 229441 then (2055,1) else (bif Nat.ble m 160801 then (bif Nat.beq m 160801 then (13399,2) else (bif Nat.ble m 139129 then (bif Nat.beq m 139129 then (3809,1) else (bif Nat.ble m 124609 then (bif Nat.beq m 124609 then (1265,1) else (bif Nat.ble m 120409 then (bif Nat.beq m 120409 then (9867,1) else (bif Nat.ble m 113569 then (bif Nat.beq m 113569 then (18926,1) else (0,0)) else
    (0,0))) else
    (bif Nat.ble m 121801 then (bif Nat.beq m 121801 then (20298,1) else (0,0)) else
    (0,0)))) else
    (bif Nat.ble m 134689 then (bif Nat.beq m 134689 then (22446,1) else (bif Nat.ble m 128881 then (bif Nat.beq m 128881 then (63,1) else (0,0)) else
    (0,0))) else
    (0,0)))) else
    (bif Nat.ble m 151263 then (bif Nat.beq m 151263 then (75626,1) else (bif Nat.ble m 146689 then (bif Nat.beq m 146689 then (5640,1) else (bif Nat.ble m 143641 then (bif Nat.beq m 143641 then (7979,1) else (0,0)) else
    (0,0))) else
    (0,0))) else
    (bif Nat.ble m 157609 then (bif Nat.beq m 157609 then (96,1) else (bif Nat.ble m 151321 then (bif Nat.beq m 151321 then (4065,1) else (0,0)) else
    (0,0))) else
    (0,0))))) else
    (bif Nat.ble m 196249 then (bif Nat.beq m 196249 then (16353,2) else (bif Nat.ble m 185761 then (bif Nat.beq m 185761 then (10319,1) else (bif Nat.ble m 175561 then (bif Nat.beq m 175561 then (14499,1) else (bif Nat.ble m 167281 then (bif Nat.beq m 167281 then (6432,1) else (0,0)) else
    (0,0))) else
    (bif Nat.ble m 177241 then (bif Nat.beq m 177241 then (29538,1) else (0,0)) else
    (0,0)))) else
    (bif Nat.ble m 192721 then (bif Nat.beq m 192721 then (16059,1) else (bif Nat.ble m 187489 then (bif Nat.beq m 187489 then (843,1) else (0,0)) else
    (0,0))) else
    (0,0)))) else
    (bif Nat.ble m 212521 then (bif Nat.beq m 212521 then (2724,1) else (bif Nat.ble m 208849 then (bif Nat.beq m 208849 then (5709,1) else (bif Nat.ble m 201601 then (bif Nat.beq m 201601 then (1722,1) else (0,0)) else
    (0,0))) else
    (0,0))) else
    (bif Nat.ble m 218089 then (bif Nat.beq m 218089 then (1470,1) else (bif Nat.ble m 214369 then (bif Nat.beq m 214369 then (35726,1) else (0,0)) else
    (0,0))) else
    (0,0)))))) else
    (bif Nat.ble m 323761 then (bif Nat.beq m 323761 then (26815,1) else (bif Nat.ble m 273529 then (bif Nat.beq m 273529 then (5065,1) else (bif Nat.ble m 253009 then (bif Nat.beq m 253009 then (937,1) else (bif Nat.ble m 241081 then (bif Nat.beq m 241081 then (6625,1) else (bif Nat.ble m 237169 then (bif Nat.beq m 237169 then (6078,1) else (0,0)) else
    (0,0))) else
    (bif Nat.ble m 249001 then (bif Nat.beq m 249001 then (41498,1) else (0,0)) else
    (0,0)))) else
    (bif Nat.ble m 271441 then (bif Nat.beq m 271441 then (1674,1) else (bif Nat.ble m 259081 then (bif Nat.beq m 259081 then (21589,1) else (0,0)) else
    (0,0))) else
    (0,0)))) else
    (bif Nat.ble m 310249 then (bif Nat.beq m 310249 then (1149,1) else (bif Nat.ble m 299209 then (bif Nat.beq m 299209 then (24933,1) else (bif Nat.ble m 292681 then (bif Nat.beq m 292681 then (7860,1) else (0,0)) else
    (0,0))) else
    (0,0))) else
    (bif Nat.ble m 321489 then (bif Nat.beq m 321489 then (39900,1) else (bif Nat.ble m 316969 then (bif Nat.beq m 316969 then (52826,1) else (0,0)) else
    (0,0))) else
    (0,0))))) else
    (bif Nat.ble m 361201 then (bif Nat.beq m 361201 then (10033,1) else (bif Nat.ble m 344569 then (bif Nat.beq m 344569 then (9345,1) else (bif Nat.ble m 332929 then (bif Nat.beq m 332929 then (1820,1) else (bif Nat.ble m 326041 then (bif Nat.beq m 326041 then (54338,1) else (0,0)) else
    (0,0))) else
    (0,0))) else
    (bif Nat.ble m 358801 then (bif Nat.beq m 358801 then (7290,1) else (bif Nat.ble m 351649 then (bif Nat.beq m 351649 then (9636,1) else (0,0)) else
    (0,0))) else
    (0,0)))) else
    (bif Nat.ble m 375769 then (bif Nat.beq m 375769 then (6957,1) else (bif Nat.ble m 368449 then (bif Nat.beq m 368449 then (10165,1) else (bif Nat.ble m 363609 then (bif Nat.beq m 363609 then (1185,1) else (0,0)) else
    (0,0))) else
    (0,0))) else
    (bif Nat.ble m 383161 then (bif Nat.beq m 383161 then (63858,1) else (bif Nat.ble m 380689 then (bif Nat.beq m 380689 then (2373,2) else (0,0)) else
    (0,0))) else
    (0,0)))))))) else
    (bif Nat.ble m 682587 then (bif Nat.beq m 682587 then (292530,1) else (bif Nat.ble m 528529 then (bif Nat.beq m 528529 then (14205,1) else (bif Nat.ble m 434281 then (bif Nat.beq m 434281 then (12063,1) else (bif Nat.ble m 410881 then (bif Nat.beq m 410881 then (11325,1) else (bif Nat.ble m 398161 then (bif Nat.beq m 398161 then (1230,1) else (bif Nat.ble m 395307 then (bif Nat.beq m 395307 then (6993,4) else (bif Nat.ble m 387099 then (bif Nat.beq m 387099 then (48386,1) else (0,0)) else
    (0,0))) else
    (bif Nat.ble m 397953 then (bif Nat.beq m 397953 then (3279,2) else (0,0)) else
    (0,0)))) else
    (bif Nat.ble m 408483 then (bif Nat.beq m 408483 then (94224,1) else (bif Nat.ble m 400221 then (bif Nat.beq m 400221 then (42879,2) else (0,0)) else
    (0,0))) else
    (0,0)))) else
    (bif Nat.ble m 418609 then (bif Nat.beq m 418609 then (23255,1) else (bif Nat.ble m 413449 then (bif Nat.beq m 413449 then (3180,1) else (bif Nat.ble m 413343 then (bif Nat.beq m 413343 then (98835,2) else (0,0)) else
    (0,0))) else
    (0,0))) else
    (bif Nat.ble m 431649 then (bif Nat.beq m 431649 then (49803,2) else (bif Nat.ble m 426409 then (bif Nat.beq m 426409 then (5852,1) else (0,0)) else
    (0,0))) else
    (0,0))))) else
    (bif Nat.ble m 466489 then (bif Nat.beq m 466489 then (3978,1) else (bif Nat.ble m 452709 then (bif Nat.beq m 452709 then (5728,3) else (bif Nat.ble m 446631 then (bif Nat.beq m 446631 then (95703,2) else (bif Nat.ble m 436921 then (bif Nat.beq m 436921 then (72818,1) else (0,0)) else
    (0,0))) else
    (bif Nat.ble m 449307 then (bif Nat.beq m 449307 then (27111,4) else (0,0)) else
    (0,0)))) else
    (bif Nat.ble m 458329 then (bif Nat.beq m 458329 then (129,16) else (bif Nat.ble m 452929 then (bif Nat.beq m 452929 then (12285,1) else (0,0)) else
    (0,0))) else
    (0,0)))) else
    (bif Nat.ble m 502681 then (bif Nat.beq m 502681 then (3222,1) else (bif Nat.ble m 491401 then (bif Nat.beq m 491401 then (6720,1) else (bif Nat.ble m 477481 then (bif Nat.beq m 477481 then (79578,1) else (0,0)) else
    (0,0))) else
    (0,0))) else
    (bif Nat.ble m 518319 then (bif Nat.beq m 518319 then (47118,1) else (bif Nat.ble m 516961 then (bif Nat.beq m 516961 then (3535,2) else (0,0)) else
    (0,0))) else
    (0,0)))))) else
    (bif Nat.ble m 610173 then (bif Nat.beq m 610173 then (305081,1) else (bif Nat.ble m 564001 then (bif Nat.beq m 564001 then (3810,1) else (bif Nat.ble m 546121 then (bif Nat.beq m 546121 then (30339,1) else (bif Nat.ble m 537289 then (bif Nat.beq m 537289 then (14729,1) else (bif Nat.ble m 533871 then (bif Nat.beq m 533871 then (160,7) else (0,0)) else
    (0,0))) else
    (bif Nat.ble m 544563 then (bif Nat.beq m 544563 then (135765,2) else (0,0)) else
    (0,0)))) else
    (bif Nat.ble m 558009 then (bif Nat.beq m 558009 then (128766,1) else (bif Nat.ble m 552049 then (bif Nat.beq m 552049 then (46003,1) else (0,0)) else
    (0,0))) else
    (0,0)))) else
    (bif Nat.ble m 579121 then (bif Nat.beq m 579121 then (7170,1) else (bif Nat.ble m 573049 then (bif Nat.beq m 573049 then (31835,1) else (bif Nat.ble m 570807 then (bif Nat.beq m 570807 then (1110,128) else (0,0)) else
    (0,0))) else
    (0,0))) else
    (bif Nat.ble m 597529 then (bif Nat.beq m 597529 then (2553,2) else (bif Nat.ble m 591361 then (bif Nat.beq m 591361 then (49279,1) else (0,0)) else
    (0,0))) else
    (0,0))))) else
    (bif Nat.ble m 654481 then (bif Nat.beq m 654481 then (36359,1) else (bif Nat.ble m 620289 then (bif Nat.beq m 620289 then (2544,5) else (bif Nat.ble m 616137 then (bif Nat.beq m 616137 then (19203,16) else (bif Nat.ble m 613089 then (bif Nat.beq m 613089 then (76347,2) else (0,0)) else
    (0,0))) else
    (bif Nat.ble m 619369 then (bif Nat.beq m 619369 then (23820,1) else (0,0)) else
    (0,0)))) else
    (bif Nat.ble m 641601 then (bif Nat.beq m 641601 then (79989,1) else (bif Nat.ble m 635209 then (bif Nat.beq m 635209 then (17425,1) else (0,0)) else
    (0,0))) else
    (0,0)))) else
    (bif Nat.ble m 674041 then (bif Nat.beq m 674041 then (56169,1) else (bif Nat.ble m 658503 then (bif Nat.beq m 658503 then (19954,1) else (bif Nat.ble m 657721 then (bif Nat.beq m 657721 then (36539,1) else (0,0)) else
    (0,0))) else
    (0,0))) else
    (bif Nat.ble m 680943 then (bif Nat.beq m 680943 then (1275,4) else (bif Nat.ble m 677329 then (bif Nat.beq m 677329 then (54615,1) else (0,0)) else
    (0,0))) else
    (0,0))))))) else
    (bif Nat.ble m 829921 then (bif Nat.beq m 829921 then (23053,2) else (bif Nat.ble m 757687 then (bif Nat.beq m 757687 then (126279,1) else (bif Nat.ble m 727609 then (bif Nat.beq m 727609 then (60633,1) else (bif Nat.ble m 703921 then (bif Nat.beq m 703921 then (1128,1) else (bif Nat.ble m 687241 then (bif Nat.beq m 687241 then (4242,1) else (bif Nat.ble m 683929 then (bif Nat.beq m 683929 then (12665,1) else (0,0)) else
    (0,0))) else
    (bif Nat.ble m 700569 then (bif Nat.beq m 700569 then (87360,1) else (0,0)) else
    (0,0)))) else
    (bif Nat.ble m 726761 then (bif Nat.beq m 726761 then (363375,1) else (bif Nat.ble m 715563 then (bif Nat.beq m 715563 then (83798,1) else (0,0)) else
    (0,0))) else
    (0,0)))) else
    (bif Nat.ble m 744769 then (bif Nat.beq m 744769 then (6806,1) else (bif Nat.ble m 737881 then (bif Nat.beq m 737881 then (12111,1) else (bif Nat.ble m 734449 then (bif Nat.beq m 734449 then (61203,1) else (0,0)) else
    (0,0))) else
    (0,0))) else
    (bif Nat.ble m 753571 then (bif Nat.beq m 753571 then (276,1) else (bif Nat.ble m 751689 then (bif Nat.beq m 751689 then (46770,1) else (0,0)) else
    (0,0))) else
    (0,0))))) else
    (bif Nat.ble m 789507 then (bif Nat.beq m 789507 then (2322,8) else (bif Nat.ble m 776161 then (bif Nat.beq m 776161 then (43119,1) else (bif Nat.ble m 769129 then (bif Nat.beq m 769129 then (390,1) else (bif Nat.ble m 762129 then (bif Nat.beq m 762129 then (189786,1) else (0,0)) else
    (0,0))) else
    (bif Nat.ble m 771147 then (bif Nat.beq m 771147 then (2835,16) else (0,0)) else
    (0,0)))) else
    (bif Nat.ble m 786769 then (bif Nat.beq m 786769 then (65563,1) else (bif Nat.ble m 779689 then (bif Nat.beq m 779689 then (7095,1) else (0,0)) else
    (0,0))) else
    (0,0)))) else
    (bif Nat.ble m 804357 then (bif Nat.beq m 804357 then (2059,64) else (bif Nat.ble m 793881 then (bif Nat.beq m 793881 then (15054,1) else (bif Nat.ble m 789929 then (bif Nat.beq m 789929 then (60762,1) else (0,0)) else
    (0,0))) else
    (0,0))) else
    (bif Nat.ble m 822649 then (bif Nat.beq m 822649 then (22851,1) else (bif Nat.ble m 807003 then (bif Nat.beq m 807003 then (73362,1) else (0,0)) else
    (0,0))) else
    (0,0)))))) else
    (bif Nat.ble m 925101 then (bif Nat.beq m 925101 then (6030,2) else (bif Nat.ble m 885481 then (bif Nat.beq m 885481 then (18096,1) else (bif Nat.ble m 863041 then (bif Nat.beq m 863041 then (5532,1) else (bif Nat.ble m 844561 then (bif Nat.beq m 844561 then (23214,1) else (bif Nat.ble m 839523 then (bif Nat.beq m 839523 then (29916,1) else (0,0)) else
    (0,0))) else
    (bif Nat.ble m 845883 then (bif Nat.beq m 845883 then (14985,4) else (0,0)) else
    (0,0)))) else
    (bif Nat.ble m 877969 then (bif Nat.beq m 877969 then (16254,1) else (bif Nat.ble m 866761 then (bif Nat.beq m 866761 then (70539,1) else (0,0)) else
    (0,0))) else
    (0,0)))) else
    (bif Nat.ble m 902289 then (bif Nat.beq m 902289 then (15990,2) else (bif Nat.ble m 896809 then (bif Nat.beq m 896809 then (24105,1) else (bif Nat.ble m 890771 then (bif Nat.beq m 890771 then (22269,1) else (0,0)) else
    (0,0))) else
    (0,0))) else
    (bif Nat.ble m 912247 then (bif Nat.beq m 912247 then (320,9) else (bif Nat.ble m 908209 then (bif Nat.beq m 908209 then (8409,1) else (0,0)) else
    (0,0))) else
    (0,0))))) else
    (bif Nat.ble m 966289 then (bif Nat.beq m 966289 then (80523,1) else (bif Nat.ble m 942841 then (bif Nat.beq m 942841 then (52379,1) else (bif Nat.ble m 935089 then (bif Nat.beq m 935089 then (38220,1) else (bif Nat.ble m 934407 then (bif Nat.beq m 934407 then (14469,16) else (0,0)) else
    (0,0))) else
    (0,0))) else
    (bif Nat.ble m 963487 then (bif Nat.beq m 963487 then (17842,3) else (bif Nat.ble m 954529 then (bif Nat.beq m 954529 then (79543,1) else (0,0)) else
    (0,0))) else
    (0,0)))) else
    (bif Nat.ble m 985527 then (bif Nat.beq m 985527 then (9030,1) else (bif Nat.ble m 982081 then (bif Nat.beq m 982081 then (9093,1) else (bif Nat.ble m 970299 then (bif Nat.beq m 970299 then (480,1) else (0,0)) else
    (0,0))) else
    (0,0))) else
    (bif Nat.ble m 994009 then (bif Nat.beq m 994009 then (82833,1) else (bif Nat.ble m 991613 then (bif Nat.beq m 991613 then (495801,1) else (0,0)) else
    (0,0))) else
    (0,0))))))))

def test (m c : ℕ) : Bool :=
  bif Nat.ble (c+11) m && Nat.ble m (10*c+10) && Nat.ble m 1000009 then
    let (t,g) := certificate m
    bif Nat.beq g 0 then rows.any fun x => Nat.beq x.m m && Nat.beq (10*x.A) c
    else reject (m-10) c t g
  else true

end DecimalFixedPoint.Tiny
