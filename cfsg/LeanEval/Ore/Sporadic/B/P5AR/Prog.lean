module

public import CFSG.Monster.B.Pinned.Primes.Program

public section

namespace CFSG.LeanEval.Ore.P5AR

open CFSG.Monster.B.Primes.Native in
/-- register program: `hsAFive`, `hsBFive` in registers 18, 20, then `q0B hsBFive q0B⁻¹` and
the word `w1Letters` -/
@[expose] def prog : List Ins := [.mu 1 2 3, .mu 3 2 4, .mu 3 4 5, .mu 3 5 6, .mu 6 3 7, .mu 7 4 8, .mu 3 8 9, .mu 3 9 10, .mu 10 8 2, .pwr 14 2 3, .mu 6 7 8, .pwr 17 8 9, .iv 1 4, .mu 4 9 8, .mu 8 1 4, .mu 4 3 5, .mu 5 3 6, .mu 6 6 7, .mu 7 5 8, .iv 3 7, .mu 7 4 6, .mu 6 3 7, .mu 5 5 6, .mu 7 6 5, .iv 5 4, .mu 4 8 6, .mu 6 5 4, .iv 4 5, .mu 5 3 6, .mu 6 4 5, .mu 5 5 6, .mu 3 6 7, .mu 4 7 8, .mu 8 7 4, .iv 4 5, .mu 5 3 6, .mu 6 4 5, .mu 5 5 6, .mu 3 6 7, .mu 4 7 8, .mu 8 7 1, .pwr 14 2 11, .pwr 15 2 12, .pwr 3 1 13, .mu 1 12 14, .mu 14 13 15, .mu 12 12 16, .pwr 12 15 17, .mu 16 17 18, .pwr 9 15 19, .mu 12 19 20, .pwr 5 2 22, .iv 22 23, .mu 22 18 24, .mu 24 23 25, .iv 18 26, .iv 20 27, .mu 20 26 28, .mu 20 28 29, .mu 26 29 30, .mu 27 30 31, .mu 26 31 32, .mu 20 32 33, .mu 26 33 34, .mu 27 34 35, .mu 26 35 36, .mu 27 36 37, .mu 26 37 38, .mu 20 38 39, .mu 26 39 40, .mu 27 40 41, .mu 27 41 42, .mu 26 42 43, .mu 20 43 44, .mu 20 44 45, .mu 26 45 46, .mu 27 46 47, .mu 27 47 48, .mu 26 48 49, .mu 27 49 50, .mu 27 50 51, .mu 26 51 52, .mu 27 52 53, .mu 26 53 54, .mu 27 54 55, .mu 26 55 56, .mu 27 56 57, .mu 26 57 58, .mu 20 58 59, .mu 26 59 60, .mu 27 60 61, .mu 26 61 62, .mu 20 62 63, .mu 26 63 64, .mu 20 64 65, .mu 26 65 66, .mu 20 66 67, .mu 26 67 68, .mu 27 68 69, .mu 26 69 70, .mu 27 70 71, .mu 27 71 72, .mu 26 72 73, .mu 20 73 74, .mu 20 74 75, .mu 26 75 76]

end CFSG.LeanEval.Ore.P5AR
