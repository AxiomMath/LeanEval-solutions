module

public import CFSG.Monster.B.Pinned.Primes.Program

public section

namespace CFSG.LeanEval.Ore.Slp31

open CFSG.Monster.B.Primes.Native in
/-- register program (B-W) -/
@[expose] def prog : List Ins := [.mu 1 2 3, .mu 3 2 4, .mu 3 4 5, .mu 3 5 6, .mu 6 6 7, .mu 7 7 8, .mu 7 8 9, .mu 8 9 10, .mu 4 4 11, .mu 11 11 12, .mu 12 12 13, .mu 13 13 14, .mu 4 14 15, .pwr 54 15 16, .mu 16 2 17, .mu 17 15 18, .mu 3 3 19, .mu 3 19 20, .mu 20 20 21, .mu 21 21 22, .mu 3 22 23, .pwr 54 23 24, .mu 24 10 25, .mu 25 23 26, .mu 26 18 28, .mu 28 18 29, .mu 18 28 30, .mu 26 30 31, .mu 30 26 32, .pwr 18 32 33, .mu 33 31 34, .pwr 4 34 35, .mu 30 35 36, .mu 29 28 37, .mu 28 29 38, .pwr 5 37 39, .pwr 5 38 40, .mu 39 40 41, .mu 28 28 42, .mu 42 42 43, .mu 42 43 44, .mu 29 29 45, .mu 45 45 46, .mu 43 45 47, .mu 28 47 48, .mu 28 46 49, .mu 43 44 50, .mu 42 50 51, .mu 48 49 52, .mu 47 29 53, .mu 46 53 54, .mu 51 54 55, .pwr 10 29 56, .mu 50 56 57, .mu 57 44 58, .pwr 7 55 59, .pwr 3 41 60, .mu 60 36 61, .pwr 4 36 62, .mu 62 60 63, .mu 60 62 64, .mu 41 64 65, .mu 62 62 66, .mu 41 36 67, .mu 67 66 68, .mu 41 65 69, .pwr 4 61 70, .pwr 6 67 71, .mu 69 63 72, .mu 68 65 73, .mu 73 72 74, .pwr 2 71 75, .mu 70 75 76, .mu 70 71 77, .mu 76 77 78, .mu 78 74 79, .mu 59 79 80, .mu 80 58 81, .pwr 14 81 201]

end CFSG.LeanEval.Ore.Slp31
