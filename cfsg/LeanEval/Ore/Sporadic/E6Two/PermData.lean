module

public import LeanEval.Ore.Sporadic.E6Two.SSData
public import LeanEval.Ore.Sporadic.E6Two.Data

/-!
# Permutation lists of the generators on the 119 points (read off the level-0 Schreier data)
-/

public section

namespace CFSG.LeanEval.Ore.E6Two

/-- The permutation `f` (as an image list), in the labelling of `CertKit.E6Two.data`. -/
@[expose] def fL : List ℕ := [78, 108, 99, 55, 73, 0, 107, 1, 101, 29, 113, 104, 86, 7, 109, 62, 25, 89, 103, 84, 19, 67, 97, 9, 33, 34, 56, 112, 82, 65, 20, 53, 30, 42, 23, 10, 66, 39, 5, 24, 90, 68, 18, 35, 118, 85, 100, 76, 2, 21, 64, 3, 54, 74, 17, 102, 43, 58, 38, 27, 116, 48, 40, 36, 88, 81, 37, 4, 70, 47, 110, 106, 41, 63, 8, 44, 91, 16, 87, 96, 92, 45, 75, 93, 80, 98, 49, 14, 105, 114, 117, 60, 22, 32, 69, 79, 115, 61, 31, 6, 51, 77, 94, 12, 15, 46, 26, 83, 72, 111, 59, 11, 52, 95, 13, 28, 50, 57, 71]

/-- The image list of the strong generator `k` on the 119 points. -/
@[expose] def sigL (k : ℕ) : List ℕ :=
  (((SSD.data.sch.getD 0 []).getD k []).map (·.1))

end CFSG.LeanEval.Ore.E6Two
