module

public import Mathlib.Algebra.Order.Group.Nat

/-!
# Numeric lemmas for the W-stage counting (case G)

`M = 3^N`, `Pa = 3^a`, `Pb = 3^b` with `a = N - ρ₊`, `b = N - ρ₋`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

theorem G_x1_num (M Pa Pb : ℕ) (hM : 729 ≤ M) (h1 : 27 * Pa ≤ M) (h2 : 9 * Pb ≤ M) :
    Pa + Pb + M / 3 + 3 * Pa + 27 + 27 < M := by
  omega

theorem G_x2_num (M N Pa Pb p1 p2 ρp ρm : ℕ) (hM : 729 ≤ M) (hN : 6 ≤ N) (hρp : 3 ≤ ρp)
    (hρm : 2 ≤ ρm) (hsum : N ≤ ρp + ρm)
    (a3 : ρp = 3 → 27 * Pa = M) (a4 : ρp = 4 → 81 * Pa = M) (a5 : 5 ≤ ρp → 243 * Pa ≤ M)
    (b2 : ρm = 2 → 9 * Pb = M) (b3 : ρm = 3 → 27 * Pb = M) (b4 : ρm = 4 → 81 * Pb = M)
    (b5 : 5 ≤ ρm → 243 * Pb ≤ M)
    (ca2 : ρm = 2 → Pa ≤ 9) (ca3 : ρm = 3 → Pa ≤ 27) (ca4 : ρm = 4 → Pa ≤ 81)
    (cb3 : ρp = 3 → Pb ≤ 27) (cb4 : ρp = 4 → Pb ≤ 81)
    (hp1 : p1 ≤ 3 * Pa) (hp1' : ρp = 3 → p1 ≤ Pa)
    (hp2 : p2 ≤ 3 * Pb) (hp2' : ρm ≤ 3 → p2 ≤ Pb) (hMN : M = 3 ^ N) :
    9 + 3 * (p1 + p2 + 3) + 9 * Pa + 81 + 81 < M := by
  omega

end CFSG.LeanEval.Ore.GLCore
