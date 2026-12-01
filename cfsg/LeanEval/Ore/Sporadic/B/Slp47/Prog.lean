module

public import CFSG.Monster.B.Pinned.Primes.Program

public section

namespace CFSG.LeanEval.Ore.Slp47

open CFSG.Monster.B.Primes.Native in
/-- register program (B-W) -/
@[expose] def prog : List Ins := [.mu 1 2 3, .mu 3 2 4, .mu 3 4 5, .mu 3 3 7, .mu 5 5 6, .mu 7 6 5, .mu 4 5 6, .pwr 7 7 2, .mu 2 4 5, .pwr 19 5 2, .mu 1 2 8, .mu 7 6 1, .pwr 3 8 6, .iv 5 8, .mu 6 8 9, .mu 6 5 10, .mu 9 10 11, .pwr 11 11 12, .mu 5 12 9, .mu 12 5 10, .mu 9 8 11, .mu 11 10 8, .mu 8 8 12, .mu 8 12 13, .mu 8 13 14, .mu 6 8 11, .mu 6 13 15, .mu 6 14 16, .mu 11 16 10, .pwr 10 10 9, .mu 16 14 18, .mu 18 16 17, .mu 17 11 10, .mu 18 10 11, .pwr 3 15 10, .mu 17 10 15, .mu 14 11 16, .mu 15 16 11, .mu 8 14 15, .mu 15 9 16, .mu 12 16 17, .mu 8 17 18, .mu 16 16 15, .mu 8 15 12, .pwr 4 18 15, .mu 15 17 16, .mu 6 16 17, .mu 13 17 15, .mu 6 9 16, .mu 16 6 9, .mu 14 9 16, .mu 13 16 17, .mu 15 16 10, .mu 10 11 9, .mu 17 17 13, .mu 8 17 14, .mu 13 14 8, .mu 12 8 18, .mu 18 9 8, .mu 6 5 10, .mu 10 5 11, .iv 10 13, .mu 13 13 12, .pwr 10 10 13, .pwr 10 11 15, .mu 11 15 14, .mu 14 12 16, .mu 2 16 17, .mu 13 15 18, .mu 17 8 16, .mu 16 18 9, .pwr 7 7 8, .mu 4 4 6, .pwr 14 6 4, .mu 6 4 5, .mu 7 7 6, .pwr 31 3 10, .mu 8 10 11, .mu 6 8 3, .mu 11 4 7, .mu 7 10 2, .mu 2 9 7, .mu 3 5 2, .mu 2 6 9, .mu 7 9 2, .pwr 17 2 3]

end CFSG.LeanEval.Ore.Slp47
