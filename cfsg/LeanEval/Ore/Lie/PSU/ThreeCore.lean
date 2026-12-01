module

public import CFSG.Open.StatedDefs
public import LeanEval.Ore.Lie.PSU.ThreeQ2
public import LeanEval.Ore.Lie.PSU.Three.Transfer

/-!
# Core of Ore for `PSU_3(q)`

States the commutator property of `SU_3(q)` modulo scalars for `q ≥ 3`
(`su3_commutator_mod_scalar`, from `SU3.su3_main` in `PSU.Three.*`) and records the small case `q = 2`
(`psu3_q_ne_two`, from `PSU.ThreeQ2`, where the group is solvable).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open

/-- **Core of `psu3`** (math content; open).  For `|K| = q²`, `q ≥ 3`, every element of
`SU₃(q)` (identity hermitian form, `StatedSU 3 q K`) is a commutator of two elements of `SU₃(q)`,
up to a scalar matrix. -/
theorem su3_commutator_mod_scalar (K : Type) [Field K] [Finite K] (q : ℕ)
    (hK : Nat.card K = q ^ 2) (hq : 3 ≤ q) (g : GL (Fin 3) K) (hg : g ∈ StatedSU 3 q K) :
    ∃ a ∈ StatedSU 3 q K, ∃ b ∈ StatedSU 3 q K, ∃ c ∈ StatedScalars (Fin 3) K,
      a * b * a⁻¹ * b⁻¹ = g * c :=
  SU3.su3_main q hK hq g hg

/-- **Small case of `psu3`** (proved in `ThreeQ2.lean`).  `PSU₃(2)` has order `72 = 2³·3²`, hence is solvable, so a
simple non-abelian `PSU₃(q)` has `q ≠ 2`. -/
theorem psu3_q_ne_two (K : Type) [Field K] [Finite K] (q : ℕ) (hK : Nat.card K = q ^ 2)
    [Finite (StatedProj (StatedSU 3 q K))] [IsSimpleGroup (StatedProj (StatedSU 3 q K))]
    (hnc : ¬ IsMulCommutative (StatedProj (StatedSU 3 q K))) : q ≠ 2 := by
  intro hq
  subst hq
  have hK4 : Nat.card K = 4 := by rw [hK]; norm_num
  exact hnc ⟨⟨fun a b => IsSimpleGroup.comm_iff_isSolvable.mpr (psu3_q2_solvable K hK4) a b⟩⟩

end CFSG.LeanEval.Ore
