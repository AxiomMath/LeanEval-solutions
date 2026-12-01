module

public import LeanEval.Ore.Sporadic.Fi22b.OuterFinal
public import LeanEval.Ore.Sporadic.Fi22b.Nc.X1_2_A
public import LeanEval.Ore.Sporadic.Fi22b.Nc.X1_2_B
public import LeanEval.Ore.Sporadic.Fi22b.Nc.X10_13_A
public import LeanEval.Ore.Sporadic.Fi22b.Nc.X10_13_B
public import LeanEval.Ore.Sporadic.Fi22b.Nc.X12_14_A
public import LeanEval.Ore.Sporadic.Fi22b.Nc.X12_14_B

/-!
# Fi22:2: the outer cover, with the three transporter-search facts discharged

`outer_hcov_closed`: given the 53 centraliser bounds (`cent_allX`), every element of
`fi22R \ fi22P` of order prime to 3 is conjugate to one of the 19 representatives `xR3 c`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.Monster.B.Fischer

theorem outer_hcov_closed
    (hcent : ∀ k < 53, Nat.card {h : fi22P // h.1 * xr k = xr k * h.1} ≤ xB.getD k 0) :
    ∀ x : ↥fi22R, (x : P) ∉ fi22P →
      ¬ 3 ∣ orderOf (x : P) → ∃ c : Fin 19, IsConj (xR3 c) x :=
  outer_hcov hcent (not_isConj_R ncX_1_2_A ncX_1_2_B)
    (not_isConj_R ncX_10_13_A ncX_10_13_B) (not_isConj_R ncX_12_14_A ncX_12_14_B)

end CFSG.LeanEval.Ore.Fi22S
