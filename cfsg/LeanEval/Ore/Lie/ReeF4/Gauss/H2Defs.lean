module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Rad
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Levi
public import LeanEval.Ore.Lie.ReeF4.Gauss.SzRank1
public import LeanEval.Ore.Lie.ReeF4.Gauss.RankOneSL2
public import LeanEval.Ore.Lie.ReeF4.Gauss.TorusAct

/-!
# `ree4_h2`: shared definitions (see `tasks/ree4_h2_plan.md`)

Orbit `A` (SL₂-type): `U_A b = ucElt (single 0 b)`, `Y_A c = reeF4Y hK c`.
Orbit `S` (Sz-type): `X_S t v = ucElt (single 1 t + single 2 v)`, `Y_S = n X_S n⁻¹`, `n = relNrepHom (blockGen 1)`.
`negA hK = w₀ radA w₀⁻¹` (in `H2Levi`, namespace `Ree4`), `w₀ = reeLongRep`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4 CFSG.SectionRank.LargeRee

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- `U_A b`. -/
@[expose] def reeUA (hK : Nat.card K = 2 ^ (2 * m + 1)) (b : K) : reeFixed ReeTag.F4 K m :=
  ucElt hK (Pi.single 0 b)

/-- `X_S t v`. -/
@[expose] def reeXS (hK : Nat.card K = 2 ^ (2 * m + 1)) (t v : K) : reeFixed ReeTag.F4 K m :=
  ucElt hK (Pi.single 1 t + Pi.single 2 v)

/-- `Y_S = n X_S n⁻¹`, the opposite group of the Sz-type orbit. -/
@[expose] def reeYS (m : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime] :
    Subgroup (reeFixed ReeTag.F4 K m) :=
  (blockX (K := K) m 1).map (MulAut.conj (relNrepHom K m (blockGen 1))).toMonoidHom

/-- `x 0`-coordinate of a unipotent element is `b`: `u = ucElt x`, `x 0 = b`. -/
@[expose] def HasC0 (hK : Nat.card K = 2 ^ (2 * m + 1)) (u : reeFixed ReeTag.F4 K m) (b : K) : Prop :=
  ∃ x : Fin 12 → K, u = ucElt hK x ∧ x 0 = b

end CFSG.LeanEval.Ore
