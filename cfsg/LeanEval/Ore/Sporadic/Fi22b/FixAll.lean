module

public import LeanEval.Ore.Sporadic.Fi22b.FixVec
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C5
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C6
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C7
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C8
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C9
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C10
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C11
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C12
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C13
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C14
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C15
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C16
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C17
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C18
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C19
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C20
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C21
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C22
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C23
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C24
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C25
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C26
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C27
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C28
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C29
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C30
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C31
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C32
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C33
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C34
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C35
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C36
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C37
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C38
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C39
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C40
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C41
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C42
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C43
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C44
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C45
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C46
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C47
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C48
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C49
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C50
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C51
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C52
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C53
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C54
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C55
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C56
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C57
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C58
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C59
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C60
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C61
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C62
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C63
public import LeanEval.Ore.Sporadic.Fi22b.Cls.C64

/-!
# `Fi22`: class facts and fixed-point vectors for all conjugacy classes

For each of the 65 conjugacy classes `i` of `Fi22` (indexed as in `Fi22b/Cls/C<i>.lean`) states
`facts_i`: the representative's centraliser order is bounded by `clsCent i`, its fixed-point
vector on the 3510 points is the tabulated `fvL[i]` (kernel evaluation), and its point-permutation
representative is certified.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.Certificates CFSG.Monster.B.Fischer CFSG.KS CFSG.KS.Raw CFSG.KC.Enum

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

@[expose] def cgL : List ℕ := [cg0, cg1, cg2, cg3, cg4, cg5, cg6, cg7, cg8, cg9, cg10, cg11, cg12, cg13, cg14, cg15, cg16, cg17, cg18, cg19, cg20, cg21, cg22, cg23, cg24, cg25, cg26, cg27, cg28, cg29, cg30, cg31, cg32, cg33, cg34, cg35, cg36, cg37, cg38, cg39, cg40, cg41, cg42, cg43, cg44, cg45, cg46, cg47, cg48, cg49, cg50, cg51, cg52, cg53, cg54, cg55, cg56, cg57, cg58, cg59, cg60, cg61, cg62, cg63, cg64]

@[expose] def fvL : List (List ℕ) := [[3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510, 3510], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3510, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3510, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3510, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3510, 1, 1, 1, 1, 1, 1, 1, 1], [694, 3510, 694, 3510, 694, 3510, 694, 3510, 694, 3510, 694, 3510, 694, 3510, 694, 3510, 694, 3510, 694, 3510, 694, 3510, 694, 3510, 694, 3510, 694, 3510, 694, 3510], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 694, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3510, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 694, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3510, 1, 1, 1, 1, 1, 1, 1, 1], [182, 3510, 182, 3510, 182, 3510, 182, 3510, 182, 3510, 182, 3510, 182, 3510, 182, 3510, 182, 3510, 182, 3510, 182, 3510, 182, 3510, 182, 3510, 182, 3510, 182, 3510], [126, 126, 3510, 126, 126, 3510, 126, 126, 3510, 126, 126, 3510, 126, 126, 3510, 126, 126, 3510, 126, 126, 3510, 126, 126, 3510, 126, 126, 3510, 126, 126, 3510], [38, 182, 38, 3510, 38, 182, 38, 3510, 38, 182, 38, 3510, 38, 182, 38, 3510, 38, 182, 38, 3510, 38, 182, 38, 3510, 38, 182, 38, 3510, 38, 182], [14, 126, 182, 126, 14, 3510, 14, 126, 182, 126, 14, 3510, 14, 126, 182, 126, 14, 3510, 14, 126, 182, 126, 14, 3510, 14, 126, 182, 126, 14, 3510], [6, 38, 6, 182, 6, 38, 6, 3510, 6, 38, 6, 182, 6, 38, 6, 3510, 6, 38, 6, 182, 6, 38, 6, 3510, 6, 38, 6, 182, 6, 38], [2, 14, 38, 126, 2, 182, 2, 126, 38, 14, 2, 3510, 2, 14, 38, 126, 2, 182, 2, 126, 38, 14, 2, 3510, 2, 14, 38, 126, 2, 182], [0, 2, 6, 14, 0, 38, 0, 126, 6, 2, 0, 182, 0, 2, 6, 126, 0, 38, 0, 14, 6, 2, 0, 3510, 0, 2, 6, 14, 0, 38], [36, 36, 3510, 36, 36, 3510, 36, 36, 3510, 36, 36, 3510, 36, 36, 3510, 36, 36, 3510, 36, 36, 3510, 36, 36, 3510, 36, 36, 3510, 36, 36, 3510], [30, 182, 30, 3510, 30, 182, 30, 3510, 30, 182, 30, 3510, 30, 182, 30, 3510, 30, 182, 30, 3510, 30, 182, 30, 3510, 30, 182, 30, 3510, 30, 182], [8, 36, 182, 36, 8, 3510, 8, 36, 182, 36, 8, 3510, 8, 36, 182, 36, 8, 3510, 8, 36, 182, 36, 8, 3510, 8, 36, 182, 36, 8, 3510], [0, 8, 30, 36, 0, 182, 0, 36, 30, 8, 0, 3510, 0, 8, 30, 36, 0, 182, 0, 36, 30, 8, 0, 3510, 0, 8, 30, 36, 0, 182], [54, 3510, 54, 3510, 54, 3510, 54, 3510, 54, 3510, 54, 3510, 54, 3510, 54, 3510, 54, 3510, 54, 3510, 54, 3510, 54, 3510, 54, 3510, 54, 3510, 54, 3510], [6, 54, 6, 3510, 6, 54, 6, 3510, 6, 54, 6, 3510, 6, 54, 6, 3510, 6, 54, 6, 3510, 6, 54, 6, 3510, 6, 54, 6, 3510, 6, 54], [2, 6, 2, 54, 2, 6, 2, 3510, 2, 6, 2, 54, 2, 6, 2, 3510, 2, 6, 2, 54, 2, 6, 2, 3510, 2, 6, 2, 54, 2, 6], [2, 14, 38, 126, 2, 182, 2, 126, 38, 14, 2, 3510, 2, 14, 38, 126, 2, 182, 2, 126, 38, 14, 2, 3510, 2, 14, 38, 126, 2, 182], [6, 38, 6, 182, 6, 38, 6, 3510, 6, 38, 6, 182, 6, 38, 6, 3510, 6, 38, 6, 182, 6, 38, 6, 3510, 6, 38, 6, 182, 6, 38], [0, 2, 6, 14, 0, 38, 0, 126, 6, 2, 0, 182, 0, 2, 6, 126, 0, 38, 0, 14, 6, 2, 0, 3510, 0, 2, 6, 14, 0, 38], [6, 126, 54, 126, 6, 3510, 6, 126, 54, 126, 6, 3510, 6, 126, 54, 126, 6, 3510, 6, 126, 54, 126, 6, 3510, 6, 126, 54, 126, 6, 3510], [14, 182, 14, 3510, 14, 182, 14, 3510, 14, 182, 14, 3510, 14, 182, 14, 3510, 14, 182, 14, 3510, 14, 182, 14, 3510, 14, 182, 14, 3510, 14, 182], [2, 14, 14, 126, 2, 182, 2, 126, 14, 14, 2, 3510, 2, 14, 14, 126, 2, 182, 2, 126, 14, 14, 2, 3510, 2, 14, 14, 126, 2, 182], [3, 3, 3, 3, 3, 3, 3510, 3, 3, 3, 3, 3, 3, 3510, 3, 3, 3, 3, 3, 3, 3510, 3, 3, 3, 3, 3, 3, 3510, 3, 3], [0, 0, 3, 0, 0, 3, 126, 0, 3, 0, 0, 3, 0, 126, 3, 0, 0, 3, 0, 0, 3510, 0, 0, 3, 0, 0, 3, 126, 0, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3510, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3510, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3510, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3510, 0, 0, 0, 0], [10, 10, 10, 10, 3510, 10, 10, 10, 10, 3510, 10, 10, 10, 10, 3510, 10, 10, 10, 10, 3510, 10, 10, 10, 10, 3510, 10, 10, 10, 10, 3510], [1, 1, 10, 1, 126, 10, 1, 1, 10, 126, 1, 10, 1, 1, 3510, 1, 1, 10, 1, 126, 10, 1, 1, 10, 126, 1, 10, 1, 1, 3510], [2, 10, 2, 10, 182, 10, 2, 10, 2, 3510, 2, 10, 2, 10, 182, 10, 2, 10, 2, 3510, 2, 10, 2, 10, 182, 10, 2, 10, 2, 3510], [6, 14, 30, 126, 6, 182, 6, 126, 30, 14, 6, 3510, 6, 14, 30, 126, 6, 182, 6, 126, 30, 14, 6, 3510, 6, 14, 30, 126, 6, 182], [46, 126, 694, 126, 46, 3510, 46, 126, 694, 126, 46, 3510, 46, 126, 694, 126, 46, 3510, 46, 126, 694, 126, 46, 3510, 46, 126, 694, 126, 46, 3510], [0, 0, 3510, 0, 0, 3510, 0, 0, 3510, 0, 0, 3510, 0, 0, 3510, 0, 0, 3510, 0, 0, 3510, 0, 0, 3510, 0, 0, 3510, 0, 0, 3510], [0, 0, 54, 0, 0, 3510, 0, 0, 54, 0, 0, 3510, 0, 0, 54, 0, 0, 3510, 0, 0, 54, 0, 0, 3510, 0, 0, 54, 0, 0, 3510], [27, 27, 3510, 27, 27, 3510, 27, 27, 3510, 27, 27, 3510, 27, 27, 3510, 27, 27, 3510, 27, 27, 3510, 27, 27, 3510, 27, 27, 3510, 27, 27, 3510], [3, 27, 54, 27, 3, 3510, 3, 27, 54, 27, 3, 3510, 3, 27, 54, 27, 3, 3510, 3, 27, 54, 27, 3, 3510, 3, 27, 54, 27, 3, 3510], [3, 3, 6, 27, 3, 54, 3, 27, 6, 3, 3, 3510, 3, 3, 6, 27, 3, 54, 3, 27, 6, 3, 3, 3510, 3, 3, 6, 27, 3, 54], [6, 36, 54, 36, 6, 3510, 6, 36, 54, 36, 6, 3510, 6, 36, 54, 36, 6, 3510, 6, 36, 54, 36, 6, 3510, 6, 36, 54, 36, 6, 3510], [10, 36, 694, 36, 10, 3510, 10, 36, 694, 36, 10, 3510, 10, 36, 694, 36, 10, 3510, 10, 36, 694, 36, 10, 3510, 10, 36, 694, 36, 10, 3510], [12, 36, 54, 36, 12, 3510, 12, 36, 54, 36, 12, 3510, 12, 36, 54, 36, 12, 3510, 12, 36, 54, 36, 12, 3510, 12, 36, 54, 36, 12, 3510], [0, 12, 6, 36, 0, 54, 0, 36, 6, 12, 0, 3510, 0, 12, 6, 36, 0, 54, 0, 36, 6, 12, 0, 3510, 0, 12, 6, 36, 0, 54], [0, 0, 6, 0, 0, 54, 0, 0, 6, 0, 0, 3510, 0, 0, 6, 0, 0, 54, 0, 0, 6, 0, 0, 3510, 0, 0, 6, 0, 0, 54], [3, 3, 6, 27, 3, 54, 3, 27, 6, 3, 3, 3510, 3, 3, 6, 27, 3, 54, 3, 27, 6, 3, 3, 3510, 3, 3, 6, 27, 3, 54], [4, 10, 4, 10, 694, 10, 4, 10, 4, 3510, 4, 10, 4, 10, 694, 10, 4, 10, 4, 3510, 4, 10, 4, 10, 694, 10, 4, 10, 4, 3510], [1, 1, 4, 1, 46, 10, 1, 1, 4, 126, 1, 10, 1, 1, 694, 1, 1, 10, 1, 126, 4, 1, 1, 10, 46, 1, 4, 1, 1, 3510], [11, 27, 182, 27, 11, 3510, 11, 27, 182, 27, 11, 3510, 11, 27, 182, 27, 11, 3510, 11, 27, 182, 27, 11, 3510, 11, 27, 182, 27, 11, 3510], [11, 11, 38, 27, 11, 182, 11, 27, 38, 11, 11, 3510, 11, 11, 38, 27, 11, 182, 11, 27, 38, 11, 11, 3510, 11, 11, 38, 27, 11, 182], [6, 182, 6, 3510, 6, 182, 6, 3510, 6, 182, 6, 3510, 6, 182, 6, 3510, 6, 182, 6, 3510, 6, 182, 6, 3510, 6, 182, 6, 3510, 6, 182], [3, 11, 6, 27, 3, 182, 3, 27, 6, 11, 3, 3510, 3, 11, 6, 27, 3, 182, 3, 27, 6, 11, 3, 3510, 3, 11, 6, 27, 3, 182], [19, 27, 694, 27, 19, 3510, 19, 27, 694, 27, 19, 3510, 19, 27, 694, 27, 19, 3510, 19, 27, 694, 27, 19, 3510, 19, 27, 694, 27, 19, 3510], [3, 3, 27, 3, 3, 27, 3, 3, 3510, 3, 3, 27, 3, 3, 27, 3, 3, 3510, 3, 3, 27, 3, 3, 27, 3, 3, 3510, 3, 3, 27], [1, 3, 19, 3, 1, 27, 1, 3, 694, 3, 1, 27, 1, 3, 19, 3, 1, 3510, 1, 3, 19, 3, 1, 27, 1, 3, 694, 3, 1, 27], [1, 3, 1, 3, 1, 3, 694, 3, 1, 3, 1, 3, 1, 3510, 1, 3, 1, 3, 1, 3, 694, 3, 1, 3, 1, 3, 1, 3510, 1, 3], [2, 6, 2, 182, 2, 6, 2, 3510, 2, 6, 2, 182, 2, 6, 2, 3510, 2, 6, 2, 182, 2, 6, 2, 3510, 2, 6, 2, 182, 2, 6], [0, 2, 0, 10, 30, 2, 0, 10, 0, 182, 0, 10, 0, 2, 30, 10, 0, 2, 0, 3510, 0, 2, 0, 10, 30, 2, 0, 10, 0, 182], [0, 2, 0, 6, 0, 2, 0, 182, 0, 2, 0, 6, 0, 2, 0, 3510, 0, 2, 0, 6, 0, 2, 0, 182, 0, 2, 0, 6, 0, 2], [0, 2, 0, 6, 0, 2, 0, 182, 0, 2, 0, 6, 0, 2, 0, 3510, 0, 2, 0, 6, 0, 2, 0, 182, 0, 2, 0, 6, 0, 2], [6, 6, 27, 6, 6, 27, 6, 6, 3510, 6, 6, 27, 6, 6, 27, 6, 6, 3510, 6, 6, 27, 6, 6, 27, 6, 6, 3510, 6, 6, 27], [2, 6, 11, 6, 2, 27, 2, 6, 182, 6, 2, 27, 2, 6, 11, 6, 2, 3510, 2, 6, 11, 6, 2, 27, 2, 6, 182, 6, 2, 27], [4, 6, 19, 6, 4, 27, 4, 6, 694, 6, 4, 27, 4, 6, 19, 6, 4, 3510, 4, 6, 19, 6, 4, 27, 4, 6, 694, 6, 4, 27], [4, 6, 19, 6, 4, 27, 4, 6, 694, 6, 4, 27, 4, 6, 19, 6, 4, 3510, 4, 6, 19, 6, 4, 27, 4, 6, 694, 6, 4, 27], [0, 0, 0, 0, 0, 0, 0, 0, 3510, 0, 0, 0, 0, 0, 0, 0, 0, 3510, 0, 0, 0, 0, 0, 0, 0, 0, 3510, 0, 0, 0]]

theorem fvec_0 : fvecC cg0 = fvL.getD 0 [] := by decide +kernel

theorem facts_0 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 0 []) (clsWB.getD 0 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 0 0 ∧
    fvecC cg0 = fvL.getD 0 [] ∧ PR cg0 (repP (clsWA.getD 0 []) (clsWB.getD 0 [])) :=
  ⟨cent_le_0, fvec_0, by
    rw [← repC_0]; exact repC_pr _ _⟩

theorem fvec_1 : fvecC cg1 = fvL.getD 1 [] := by decide +kernel

theorem facts_1 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 1 []) (clsWB.getD 1 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 1 0 ∧
    fvecC cg1 = fvL.getD 1 [] ∧ PR cg1 (repP (clsWA.getD 1 []) (clsWB.getD 1 [])) :=
  ⟨cent_le_1, fvec_1, by
    rw [← repC_1]; exact repC_pr _ _⟩

theorem fvec_2 : fvecC cg2 = fvL.getD 2 [] := by decide +kernel

theorem facts_2 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 2 []) (clsWB.getD 2 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 2 0 ∧
    fvecC cg2 = fvL.getD 2 [] ∧ PR cg2 (repP (clsWA.getD 2 []) (clsWB.getD 2 [])) :=
  ⟨cent_le_2, fvec_2, by
    rw [← repC_2]; exact repC_pr _ _⟩

theorem fvec_3 : fvecC cg3 = fvL.getD 3 [] := by decide +kernel

theorem facts_3 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 3 []) (clsWB.getD 3 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 3 0 ∧
    fvecC cg3 = fvL.getD 3 [] ∧ PR cg3 (repP (clsWA.getD 3 []) (clsWB.getD 3 [])) :=
  ⟨cent_le_3, fvec_3, by
    rw [← repC_3]; exact repC_pr _ _⟩

theorem fvec_4 : fvecC cg4 = fvL.getD 4 [] := by decide +kernel

theorem facts_4 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 4 []) (clsWB.getD 4 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 4 0 ∧
    fvecC cg4 = fvL.getD 4 [] ∧ PR cg4 (repP (clsWA.getD 4 []) (clsWB.getD 4 [])) :=
  ⟨cent_le_4, fvec_4, by
    rw [← repC_4]; exact repC_pr _ _⟩

theorem fvec_5 : fvecC cg5 = fvL.getD 5 [] := by decide +kernel

theorem facts_5 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 5 []) (clsWB.getD 5 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 5 0 ∧
    fvecC cg5 = fvL.getD 5 [] ∧ PR cg5 (repP (clsWA.getD 5 []) (clsWB.getD 5 [])) :=
  ⟨cent_le_5, fvec_5, by
    rw [← repC_5]; exact repC_pr _ _⟩

theorem fvec_6 : fvecC cg6 = fvL.getD 6 [] := by decide +kernel

theorem facts_6 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 6 []) (clsWB.getD 6 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 6 0 ∧
    fvecC cg6 = fvL.getD 6 [] ∧ PR cg6 (repP (clsWA.getD 6 []) (clsWB.getD 6 [])) :=
  ⟨cent_le_6, fvec_6, by
    rw [← repC_6]; exact repC_pr _ _⟩

theorem fvec_7 : fvecC cg7 = fvL.getD 7 [] := by decide +kernel

theorem facts_7 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 7 []) (clsWB.getD 7 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 7 0 ∧
    fvecC cg7 = fvL.getD 7 [] ∧ PR cg7 (repP (clsWA.getD 7 []) (clsWB.getD 7 [])) :=
  ⟨cent_le_7, fvec_7, by
    rw [← repC_7]; exact repC_pr _ _⟩

theorem fvec_8 : fvecC cg8 = fvL.getD 8 [] := by decide +kernel

theorem facts_8 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 8 []) (clsWB.getD 8 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 8 0 ∧
    fvecC cg8 = fvL.getD 8 [] ∧ PR cg8 (repP (clsWA.getD 8 []) (clsWB.getD 8 [])) :=
  ⟨cent_le_8, fvec_8, by
    rw [← repC_8]; exact repC_pr _ _⟩

theorem fvec_9 : fvecC cg9 = fvL.getD 9 [] := by decide +kernel

theorem facts_9 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 9 []) (clsWB.getD 9 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 9 0 ∧
    fvecC cg9 = fvL.getD 9 [] ∧ PR cg9 (repP (clsWA.getD 9 []) (clsWB.getD 9 [])) :=
  ⟨cent_le_9, fvec_9, by
    rw [← repC_9]; exact repC_pr _ _⟩

theorem fvec_10 : fvecC cg10 = fvL.getD 10 [] := by decide +kernel

theorem facts_10 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 10 []) (clsWB.getD 10 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 10 0 ∧
    fvecC cg10 = fvL.getD 10 [] ∧ PR cg10 (repP (clsWA.getD 10 []) (clsWB.getD 10 [])) :=
  ⟨cent_le_10, fvec_10, by
    rw [← repC_10]; exact repC_pr _ _⟩

theorem fvec_11 : fvecC cg11 = fvL.getD 11 [] := by decide +kernel

theorem facts_11 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 11 []) (clsWB.getD 11 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 11 0 ∧
    fvecC cg11 = fvL.getD 11 [] ∧ PR cg11 (repP (clsWA.getD 11 []) (clsWB.getD 11 [])) :=
  ⟨cent_le_11, fvec_11, by
    rw [← repC_11]; exact repC_pr _ _⟩

theorem fvec_12 : fvecC cg12 = fvL.getD 12 [] := by decide +kernel

theorem facts_12 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 12 []) (clsWB.getD 12 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 12 0 ∧
    fvecC cg12 = fvL.getD 12 [] ∧ PR cg12 (repP (clsWA.getD 12 []) (clsWB.getD 12 [])) :=
  ⟨cent_le_12, fvec_12, by
    rw [← repC_12]; exact repC_pr _ _⟩

theorem fvec_13 : fvecC cg13 = fvL.getD 13 [] := by decide +kernel

theorem facts_13 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 13 []) (clsWB.getD 13 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 13 0 ∧
    fvecC cg13 = fvL.getD 13 [] ∧ PR cg13 (repP (clsWA.getD 13 []) (clsWB.getD 13 [])) :=
  ⟨cent_le_13, fvec_13, by
    rw [← repC_13]; exact repC_pr _ _⟩

theorem fvec_14 : fvecC cg14 = fvL.getD 14 [] := by decide +kernel

theorem facts_14 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 14 []) (clsWB.getD 14 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 14 0 ∧
    fvecC cg14 = fvL.getD 14 [] ∧ PR cg14 (repP (clsWA.getD 14 []) (clsWB.getD 14 [])) :=
  ⟨cent_le_14, fvec_14, by
    rw [← repC_14]; exact repC_pr _ _⟩

theorem fvec_15 : fvecC cg15 = fvL.getD 15 [] := by decide +kernel

theorem facts_15 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 15 []) (clsWB.getD 15 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 15 0 ∧
    fvecC cg15 = fvL.getD 15 [] ∧ PR cg15 (repP (clsWA.getD 15 []) (clsWB.getD 15 [])) :=
  ⟨cent_le_15, fvec_15, by
    rw [← repC_15]; exact repC_pr _ _⟩

theorem fvec_16 : fvecC cg16 = fvL.getD 16 [] := by decide +kernel

theorem facts_16 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 16 []) (clsWB.getD 16 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 16 0 ∧
    fvecC cg16 = fvL.getD 16 [] ∧ PR cg16 (repP (clsWA.getD 16 []) (clsWB.getD 16 [])) :=
  ⟨cent_le_16, fvec_16, by
    rw [← repC_16]; exact repC_pr _ _⟩

theorem fvec_17 : fvecC cg17 = fvL.getD 17 [] := by decide +kernel

theorem facts_17 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 17 []) (clsWB.getD 17 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 17 0 ∧
    fvecC cg17 = fvL.getD 17 [] ∧ PR cg17 (repP (clsWA.getD 17 []) (clsWB.getD 17 [])) :=
  ⟨cent_le_17, fvec_17, by
    rw [← repC_17]; exact repC_pr _ _⟩

theorem fvec_18 : fvecC cg18 = fvL.getD 18 [] := by decide +kernel

theorem facts_18 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 18 []) (clsWB.getD 18 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 18 0 ∧
    fvecC cg18 = fvL.getD 18 [] ∧ PR cg18 (repP (clsWA.getD 18 []) (clsWB.getD 18 [])) :=
  ⟨cent_le_18, fvec_18, by
    rw [← repC_18]; exact repC_pr _ _⟩

theorem fvec_19 : fvecC cg19 = fvL.getD 19 [] := by decide +kernel

theorem facts_19 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 19 []) (clsWB.getD 19 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 19 0 ∧
    fvecC cg19 = fvL.getD 19 [] ∧ PR cg19 (repP (clsWA.getD 19 []) (clsWB.getD 19 [])) :=
  ⟨cent_le_19, fvec_19, by
    rw [← repC_19]; exact repC_pr _ _⟩

theorem fvec_20 : fvecC cg20 = fvL.getD 20 [] := by decide +kernel

theorem facts_20 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 20 []) (clsWB.getD 20 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 20 0 ∧
    fvecC cg20 = fvL.getD 20 [] ∧ PR cg20 (repP (clsWA.getD 20 []) (clsWB.getD 20 [])) :=
  ⟨cent_le_20, fvec_20, by
    rw [← repC_20]; exact repC_pr _ _⟩

theorem fvec_21 : fvecC cg21 = fvL.getD 21 [] := by decide +kernel

theorem facts_21 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 21 []) (clsWB.getD 21 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 21 0 ∧
    fvecC cg21 = fvL.getD 21 [] ∧ PR cg21 (repP (clsWA.getD 21 []) (clsWB.getD 21 [])) :=
  ⟨cent_le_21, fvec_21, by
    rw [← repC_21]; exact repC_pr _ _⟩

theorem fvec_22 : fvecC cg22 = fvL.getD 22 [] := by decide +kernel

theorem facts_22 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 22 []) (clsWB.getD 22 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 22 0 ∧
    fvecC cg22 = fvL.getD 22 [] ∧ PR cg22 (repP (clsWA.getD 22 []) (clsWB.getD 22 [])) :=
  ⟨cent_le_22, fvec_22, by
    rw [← repC_22]; exact repC_pr _ _⟩

theorem fvec_23 : fvecC cg23 = fvL.getD 23 [] := by decide +kernel

theorem facts_23 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 23 []) (clsWB.getD 23 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 23 0 ∧
    fvecC cg23 = fvL.getD 23 [] ∧ PR cg23 (repP (clsWA.getD 23 []) (clsWB.getD 23 [])) :=
  ⟨cent_le_23, fvec_23, by
    rw [← repC_23]; exact repC_pr _ _⟩

theorem fvec_24 : fvecC cg24 = fvL.getD 24 [] := by decide +kernel

theorem facts_24 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 24 []) (clsWB.getD 24 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 24 0 ∧
    fvecC cg24 = fvL.getD 24 [] ∧ PR cg24 (repP (clsWA.getD 24 []) (clsWB.getD 24 [])) :=
  ⟨cent_le_24, fvec_24, by
    rw [← repC_24]; exact repC_pr _ _⟩

theorem fvec_25 : fvecC cg25 = fvL.getD 25 [] := by decide +kernel

theorem facts_25 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 25 []) (clsWB.getD 25 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 25 0 ∧
    fvecC cg25 = fvL.getD 25 [] ∧ PR cg25 (repP (clsWA.getD 25 []) (clsWB.getD 25 [])) :=
  ⟨cent_le_25, fvec_25, by
    rw [← repC_25]; exact repC_pr _ _⟩

theorem fvec_26 : fvecC cg26 = fvL.getD 26 [] := by decide +kernel

theorem facts_26 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 26 []) (clsWB.getD 26 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 26 0 ∧
    fvecC cg26 = fvL.getD 26 [] ∧ PR cg26 (repP (clsWA.getD 26 []) (clsWB.getD 26 [])) :=
  ⟨cent_le_26, fvec_26, by
    rw [← repC_26]; exact repC_pr _ _⟩

theorem fvec_27 : fvecC cg27 = fvL.getD 27 [] := by decide +kernel

theorem facts_27 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 27 []) (clsWB.getD 27 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 27 0 ∧
    fvecC cg27 = fvL.getD 27 [] ∧ PR cg27 (repP (clsWA.getD 27 []) (clsWB.getD 27 [])) :=
  ⟨cent_le_27, fvec_27, by
    rw [← repC_27]; exact repC_pr _ _⟩

theorem fvec_28 : fvecC cg28 = fvL.getD 28 [] := by decide +kernel

theorem facts_28 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 28 []) (clsWB.getD 28 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 28 0 ∧
    fvecC cg28 = fvL.getD 28 [] ∧ PR cg28 (repP (clsWA.getD 28 []) (clsWB.getD 28 [])) :=
  ⟨cent_le_28, fvec_28, by
    rw [← repC_28]; exact repC_pr _ _⟩

theorem fvec_29 : fvecC cg29 = fvL.getD 29 [] := by decide +kernel

theorem facts_29 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 29 []) (clsWB.getD 29 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 29 0 ∧
    fvecC cg29 = fvL.getD 29 [] ∧ PR cg29 (repP (clsWA.getD 29 []) (clsWB.getD 29 [])) :=
  ⟨cent_le_29, fvec_29, by
    rw [← repC_29]; exact repC_pr _ _⟩

theorem fvec_30 : fvecC cg30 = fvL.getD 30 [] := by decide +kernel

theorem facts_30 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 30 []) (clsWB.getD 30 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 30 0 ∧
    fvecC cg30 = fvL.getD 30 [] ∧ PR cg30 (repP (clsWA.getD 30 []) (clsWB.getD 30 [])) :=
  ⟨cent_le_30, fvec_30, by
    rw [← repC_30]; exact repC_pr _ _⟩

theorem fvec_31 : fvecC cg31 = fvL.getD 31 [] := by decide +kernel

theorem facts_31 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 31 []) (clsWB.getD 31 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 31 0 ∧
    fvecC cg31 = fvL.getD 31 [] ∧ PR cg31 (repP (clsWA.getD 31 []) (clsWB.getD 31 [])) :=
  ⟨cent_le_31, fvec_31, by
    rw [← repC_31]; exact repC_pr _ _⟩

theorem fvec_32 : fvecC cg32 = fvL.getD 32 [] := by decide +kernel

theorem facts_32 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 32 []) (clsWB.getD 32 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 32 0 ∧
    fvecC cg32 = fvL.getD 32 [] ∧ PR cg32 (repP (clsWA.getD 32 []) (clsWB.getD 32 [])) :=
  ⟨cent_le_32, fvec_32, by
    rw [← repC_32]; exact repC_pr _ _⟩

theorem fvec_33 : fvecC cg33 = fvL.getD 33 [] := by decide +kernel

theorem facts_33 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 33 []) (clsWB.getD 33 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 33 0 ∧
    fvecC cg33 = fvL.getD 33 [] ∧ PR cg33 (repP (clsWA.getD 33 []) (clsWB.getD 33 [])) :=
  ⟨cent_le_33, fvec_33, by
    rw [← repC_33]; exact repC_pr _ _⟩

theorem fvec_34 : fvecC cg34 = fvL.getD 34 [] := by decide +kernel

theorem facts_34 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 34 []) (clsWB.getD 34 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 34 0 ∧
    fvecC cg34 = fvL.getD 34 [] ∧ PR cg34 (repP (clsWA.getD 34 []) (clsWB.getD 34 [])) :=
  ⟨cent_le_34, fvec_34, by
    rw [← repC_34]; exact repC_pr _ _⟩

theorem fvec_35 : fvecC cg35 = fvL.getD 35 [] := by decide +kernel

theorem facts_35 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 35 []) (clsWB.getD 35 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 35 0 ∧
    fvecC cg35 = fvL.getD 35 [] ∧ PR cg35 (repP (clsWA.getD 35 []) (clsWB.getD 35 [])) :=
  ⟨cent_le_35, fvec_35, by
    rw [← repC_35]; exact repC_pr _ _⟩

theorem fvec_36 : fvecC cg36 = fvL.getD 36 [] := by decide +kernel

theorem facts_36 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 36 []) (clsWB.getD 36 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 36 0 ∧
    fvecC cg36 = fvL.getD 36 [] ∧ PR cg36 (repP (clsWA.getD 36 []) (clsWB.getD 36 [])) :=
  ⟨cent_le_36, fvec_36, by
    rw [← repC_36]; exact repC_pr _ _⟩

theorem fvec_37 : fvecC cg37 = fvL.getD 37 [] := by decide +kernel

theorem facts_37 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 37 []) (clsWB.getD 37 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 37 0 ∧
    fvecC cg37 = fvL.getD 37 [] ∧ PR cg37 (repP (clsWA.getD 37 []) (clsWB.getD 37 [])) :=
  ⟨cent_le_37, fvec_37, by
    rw [← repC_37]; exact repC_pr _ _⟩

theorem fvec_38 : fvecC cg38 = fvL.getD 38 [] := by decide +kernel

theorem facts_38 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 38 []) (clsWB.getD 38 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 38 0 ∧
    fvecC cg38 = fvL.getD 38 [] ∧ PR cg38 (repP (clsWA.getD 38 []) (clsWB.getD 38 [])) :=
  ⟨cent_le_38, fvec_38, by
    rw [← repC_38]; exact repC_pr _ _⟩

theorem fvec_39 : fvecC cg39 = fvL.getD 39 [] := by decide +kernel

theorem facts_39 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 39 []) (clsWB.getD 39 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 39 0 ∧
    fvecC cg39 = fvL.getD 39 [] ∧ PR cg39 (repP (clsWA.getD 39 []) (clsWB.getD 39 [])) :=
  ⟨cent_le_39, fvec_39, by
    rw [← repC_39]; exact repC_pr _ _⟩

theorem fvec_40 : fvecC cg40 = fvL.getD 40 [] := by decide +kernel

theorem facts_40 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 40 []) (clsWB.getD 40 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 40 0 ∧
    fvecC cg40 = fvL.getD 40 [] ∧ PR cg40 (repP (clsWA.getD 40 []) (clsWB.getD 40 [])) :=
  ⟨cent_le_40, fvec_40, by
    rw [← repC_40]; exact repC_pr _ _⟩

theorem fvec_41 : fvecC cg41 = fvL.getD 41 [] := by decide +kernel

theorem facts_41 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 41 []) (clsWB.getD 41 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 41 0 ∧
    fvecC cg41 = fvL.getD 41 [] ∧ PR cg41 (repP (clsWA.getD 41 []) (clsWB.getD 41 [])) :=
  ⟨cent_le_41, fvec_41, by
    rw [← repC_41]; exact repC_pr _ _⟩

theorem fvec_42 : fvecC cg42 = fvL.getD 42 [] := by decide +kernel

theorem facts_42 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 42 []) (clsWB.getD 42 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 42 0 ∧
    fvecC cg42 = fvL.getD 42 [] ∧ PR cg42 (repP (clsWA.getD 42 []) (clsWB.getD 42 [])) :=
  ⟨cent_le_42, fvec_42, by
    rw [← repC_42]; exact repC_pr _ _⟩

theorem fvec_43 : fvecC cg43 = fvL.getD 43 [] := by decide +kernel

theorem facts_43 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 43 []) (clsWB.getD 43 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 43 0 ∧
    fvecC cg43 = fvL.getD 43 [] ∧ PR cg43 (repP (clsWA.getD 43 []) (clsWB.getD 43 [])) :=
  ⟨cent_le_43, fvec_43, by
    rw [← repC_43]; exact repC_pr _ _⟩

theorem fvec_44 : fvecC cg44 = fvL.getD 44 [] := by decide +kernel

theorem facts_44 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 44 []) (clsWB.getD 44 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 44 0 ∧
    fvecC cg44 = fvL.getD 44 [] ∧ PR cg44 (repP (clsWA.getD 44 []) (clsWB.getD 44 [])) :=
  ⟨cent_le_44, fvec_44, by
    rw [← repC_44]; exact repC_pr _ _⟩

theorem fvec_45 : fvecC cg45 = fvL.getD 45 [] := by decide +kernel

theorem facts_45 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 45 []) (clsWB.getD 45 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 45 0 ∧
    fvecC cg45 = fvL.getD 45 [] ∧ PR cg45 (repP (clsWA.getD 45 []) (clsWB.getD 45 [])) :=
  ⟨cent_le_45, fvec_45, by
    rw [← repC_45]; exact repC_pr _ _⟩

theorem fvec_46 : fvecC cg46 = fvL.getD 46 [] := by decide +kernel

theorem facts_46 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 46 []) (clsWB.getD 46 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 46 0 ∧
    fvecC cg46 = fvL.getD 46 [] ∧ PR cg46 (repP (clsWA.getD 46 []) (clsWB.getD 46 [])) :=
  ⟨cent_le_46, fvec_46, by
    rw [← repC_46]; exact repC_pr _ _⟩

theorem fvec_47 : fvecC cg47 = fvL.getD 47 [] := by decide +kernel

theorem facts_47 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 47 []) (clsWB.getD 47 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 47 0 ∧
    fvecC cg47 = fvL.getD 47 [] ∧ PR cg47 (repP (clsWA.getD 47 []) (clsWB.getD 47 [])) :=
  ⟨cent_le_47, fvec_47, by
    rw [← repC_47]; exact repC_pr _ _⟩

theorem fvec_48 : fvecC cg48 = fvL.getD 48 [] := by decide +kernel

theorem facts_48 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 48 []) (clsWB.getD 48 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 48 0 ∧
    fvecC cg48 = fvL.getD 48 [] ∧ PR cg48 (repP (clsWA.getD 48 []) (clsWB.getD 48 [])) :=
  ⟨cent_le_48, fvec_48, by
    rw [← repC_48]; exact repC_pr _ _⟩

theorem fvec_49 : fvecC cg49 = fvL.getD 49 [] := by decide +kernel

theorem facts_49 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 49 []) (clsWB.getD 49 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 49 0 ∧
    fvecC cg49 = fvL.getD 49 [] ∧ PR cg49 (repP (clsWA.getD 49 []) (clsWB.getD 49 [])) :=
  ⟨cent_le_49, fvec_49, by
    rw [← repC_49]; exact repC_pr _ _⟩

theorem fvec_50 : fvecC cg50 = fvL.getD 50 [] := by decide +kernel

theorem facts_50 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 50 []) (clsWB.getD 50 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 50 0 ∧
    fvecC cg50 = fvL.getD 50 [] ∧ PR cg50 (repP (clsWA.getD 50 []) (clsWB.getD 50 [])) :=
  ⟨cent_le_50, fvec_50, by
    rw [← repC_50]; exact repC_pr _ _⟩

theorem fvec_51 : fvecC cg51 = fvL.getD 51 [] := by decide +kernel

theorem facts_51 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 51 []) (clsWB.getD 51 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 51 0 ∧
    fvecC cg51 = fvL.getD 51 [] ∧ PR cg51 (repP (clsWA.getD 51 []) (clsWB.getD 51 [])) :=
  ⟨cent_le_51, fvec_51, by
    rw [← repC_51]; exact repC_pr _ _⟩

theorem fvec_52 : fvecC cg52 = fvL.getD 52 [] := by decide +kernel

theorem facts_52 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 52 []) (clsWB.getD 52 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 52 0 ∧
    fvecC cg52 = fvL.getD 52 [] ∧ PR cg52 (repP (clsWA.getD 52 []) (clsWB.getD 52 [])) :=
  ⟨cent_le_52, fvec_52, by
    rw [← repC_52]; exact repC_pr _ _⟩

theorem fvec_53 : fvecC cg53 = fvL.getD 53 [] := by decide +kernel

theorem facts_53 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 53 []) (clsWB.getD 53 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 53 0 ∧
    fvecC cg53 = fvL.getD 53 [] ∧ PR cg53 (repP (clsWA.getD 53 []) (clsWB.getD 53 [])) :=
  ⟨cent_le_53, fvec_53, by
    rw [← repC_53]; exact repC_pr _ _⟩

theorem fvec_54 : fvecC cg54 = fvL.getD 54 [] := by decide +kernel

theorem facts_54 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 54 []) (clsWB.getD 54 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 54 0 ∧
    fvecC cg54 = fvL.getD 54 [] ∧ PR cg54 (repP (clsWA.getD 54 []) (clsWB.getD 54 [])) :=
  ⟨cent_le_54, fvec_54, by
    rw [← repC_54]; exact repC_pr _ _⟩

theorem fvec_55 : fvecC cg55 = fvL.getD 55 [] := by decide +kernel

theorem facts_55 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 55 []) (clsWB.getD 55 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 55 0 ∧
    fvecC cg55 = fvL.getD 55 [] ∧ PR cg55 (repP (clsWA.getD 55 []) (clsWB.getD 55 [])) :=
  ⟨cent_le_55, fvec_55, by
    rw [← repC_55]; exact repC_pr _ _⟩

theorem fvec_56 : fvecC cg56 = fvL.getD 56 [] := by decide +kernel

theorem facts_56 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 56 []) (clsWB.getD 56 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 56 0 ∧
    fvecC cg56 = fvL.getD 56 [] ∧ PR cg56 (repP (clsWA.getD 56 []) (clsWB.getD 56 [])) :=
  ⟨cent_le_56, fvec_56, by
    rw [← repC_56]; exact repC_pr _ _⟩

theorem fvec_57 : fvecC cg57 = fvL.getD 57 [] := by decide +kernel

theorem facts_57 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 57 []) (clsWB.getD 57 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 57 0 ∧
    fvecC cg57 = fvL.getD 57 [] ∧ PR cg57 (repP (clsWA.getD 57 []) (clsWB.getD 57 [])) :=
  ⟨cent_le_57, fvec_57, by
    rw [← repC_57]; exact repC_pr _ _⟩

theorem fvec_58 : fvecC cg58 = fvL.getD 58 [] := by decide +kernel

theorem facts_58 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 58 []) (clsWB.getD 58 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 58 0 ∧
    fvecC cg58 = fvL.getD 58 [] ∧ PR cg58 (repP (clsWA.getD 58 []) (clsWB.getD 58 [])) :=
  ⟨cent_le_58, fvec_58, by
    rw [← repC_58]; exact repC_pr _ _⟩

theorem fvec_59 : fvecC cg59 = fvL.getD 59 [] := by decide +kernel

theorem facts_59 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 59 []) (clsWB.getD 59 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 59 0 ∧
    fvecC cg59 = fvL.getD 59 [] ∧ PR cg59 (repP (clsWA.getD 59 []) (clsWB.getD 59 [])) :=
  ⟨cent_le_59, fvec_59, by
    rw [← repC_59]; exact repC_pr _ _⟩

theorem fvec_60 : fvecC cg60 = fvL.getD 60 [] := by decide +kernel

theorem facts_60 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 60 []) (clsWB.getD 60 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 60 0 ∧
    fvecC cg60 = fvL.getD 60 [] ∧ PR cg60 (repP (clsWA.getD 60 []) (clsWB.getD 60 [])) :=
  ⟨cent_le_60, fvec_60, by
    rw [← repC_60]; exact repC_pr _ _⟩

theorem fvec_61 : fvecC cg61 = fvL.getD 61 [] := by decide +kernel

theorem facts_61 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 61 []) (clsWB.getD 61 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 61 0 ∧
    fvecC cg61 = fvL.getD 61 [] ∧ PR cg61 (repP (clsWA.getD 61 []) (clsWB.getD 61 [])) :=
  ⟨cent_le_61, fvec_61, by
    rw [← repC_61]; exact repC_pr _ _⟩

theorem fvec_62 : fvecC cg62 = fvL.getD 62 [] := by decide +kernel

theorem facts_62 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 62 []) (clsWB.getD 62 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 62 0 ∧
    fvecC cg62 = fvL.getD 62 [] ∧ PR cg62 (repP (clsWA.getD 62 []) (clsWB.getD 62 [])) :=
  ⟨cent_le_62, fvec_62, by
    rw [← repC_62]; exact repC_pr _ _⟩

theorem fvec_63 : fvecC cg63 = fvL.getD 63 [] := by decide +kernel

theorem facts_63 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 63 []) (clsWB.getD 63 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 63 0 ∧
    fvecC cg63 = fvL.getD 63 [] ∧ PR cg63 (repP (clsWA.getD 63 []) (clsWB.getD 63 [])) :=
  ⟨cent_le_63, fvec_63, by
    rw [← repC_63]; exact repC_pr _ _⟩

theorem fvec_64 : fvecC cg64 = fvL.getD 64 [] := by decide +kernel

theorem facts_64 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 64 []) (clsWB.getD 64 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 64 0 ∧
    fvecC cg64 = fvL.getD 64 [] ∧ PR cg64 (repP (clsWA.getD 64 []) (clsWB.getD 64 [])) :=
  ⟨cent_le_64, fvec_64, by
    rw [← repC_64]; exact repC_pr _ _⟩

theorem facts_all (i : ℕ) (hi : i < 65) :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD i []) (clsWB.getD i []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD i 0 ∧
    fvecC (cgL.getD i 0) = fvL.getD i [] ∧
    PR (cgL.getD i 0) (repP (clsWA.getD i []) (clsWB.getD i [])) := by
  interval_cases i
  exacts [facts_0, facts_1, facts_2, facts_3, facts_4, facts_5, facts_6, facts_7, facts_8, facts_9, facts_10, facts_11, facts_12, facts_13, facts_14, facts_15, facts_16, facts_17, facts_18, facts_19, facts_20, facts_21, facts_22, facts_23, facts_24, facts_25, facts_26, facts_27, facts_28, facts_29, facts_30, facts_31, facts_32, facts_33, facts_34, facts_35, facts_36, facts_37, facts_38, facts_39, facts_40, facts_41, facts_42, facts_43, facts_44, facts_45, facts_46, facts_47, facts_48, facts_49, facts_50, facts_51, facts_52, facts_53, facts_54, facts_55, facts_56, facts_57, facts_58, facts_59, facts_60, facts_61, facts_62, facts_63, facts_64]

@[expose] def exPairs : List (ℕ × ℕ) := [(1, 2), (4, 5), (10, 21), (11, 20), (12, 22), (28, 29), (39, 45), (58, 59), (62, 63)]

@[expose] def excepted (i j : ℕ) : Bool := decide ((i, j) ∈ exPairs ∨ (j, i) ∈ exPairs)

theorem pairsOK : ((List.range 65).all fun i => (List.range 65).all fun j =>
    i == j || excepted i j || fvL.getD i [] != fvL.getD j []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
