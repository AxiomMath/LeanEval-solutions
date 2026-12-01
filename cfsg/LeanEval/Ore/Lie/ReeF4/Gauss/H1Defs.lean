module

public import LeanEval.Ore.Lie.ReeF4.Gauss.Steps
public import CFSG.LocalAnalysis.SectionRank.LargeRee.Torus
public import CFSG.LocalAnalysis.SectionRank.LargeRee.SuzukiData

/-! # ²F₄ H1: shared definitions (Suzuki-orbit torus and opposite root group) -/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4 CFSG.SectionRank.LargeRee

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- The Suzuki-orbit torus `T₁ = {reeTorus (fi 1) v}`. -/
@[expose] def reeTor1 (hK : Nat.card K = 2 ^ (2 * m + 1)) : Subgroup (reeFixed ReeTag.F4 K m) :=
  reeTorusSub m hK fi_one_mem_longSet

/-- `Y₁ = n X₁ n⁻¹ ≤ V`, the Suzuki-orbit opposite root group (`n = relNrepHom (blockGen 1)`). -/
@[expose] def szY (m : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime] :
    Subgroup (reeFixed ReeTag.F4 K m) :=
  (blockX (K := K) m 1).map (MulAut.conj (relNrepHom K m (blockGen 1))).toMonoidHom

end CFSG.LeanEval.Ore
