module

public import LeanEval.Ore.Lie.F4.GaussStep
public import LeanEval.Ore.Lie.F4.GaussRank1
public import LeanEval.Ore.Lie.F4.GaussBridge

/-!
# The exact flip: one root conjugation changes the torus part by `α_j^∨(1 + s c)`

If `v = y_j(c) * n` (`n ∈ NegRad j`), then conjugating `v t u` by `x_j(s)` stays in the cell with
torus part `t * α_j^∨(1 + s c)` (when `1 + s c ≠ 0`).  At `q = 3`, `c ≠ 0`, `s = c⁻¹` gives
`1 + s c = -1`, flipping the square class of `ϖ_j`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LeanEval.Ore.Chev

variable {τ : Tag} {K : Type} [Field K]

theorem flip_conj (j : Fin τ.rank) {c s : K} (hν : 1 + s * c ≠ 0) {n T0 U : ModGL τ K}
    (hn : n ∈ NegRad τ K j) (hT : T0 ∈ torusGroup τ K) (hU : U ∈ posUnipotent τ K) :
    ∃ v' ∈ negUnipotent τ K, ∃ u' ∈ posUnipotent τ K,
      xUnit τ K j s * (yUnit τ K j c * n * T0 * U) * (xUnit τ K j s)⁻¹ =
        v' * (T0 * torusElt τ K j (Units.mk0 (1 + s * c) hν)) * u' := by
  set ν : K := 1 + s * c with hνdef
  set h := torusElt τ K j (Units.mk0 ν hν) with hh
  have hhT : h ∈ torusGroup τ K := Hge_le_torus j.val (torusElt_mem_Hge j _)
  have e1 : xUnit τ K j s * yUnit τ K j c =
      yUnit τ K j (c / ν) * h * xUnit τ K j (s / ν) := xUnit_mul_yUnit j s c hν
  -- n' = x(s/ν) n x(s/ν)⁻¹ ∈ NegRad, n'' = h n' h⁻¹
  have hn' : xUnit τ K j (s / ν) * n * (xUnit τ K j (s / ν))⁻¹ ∈ NegRad τ K j :=
    conj_mem_NegRad (xUnit_mem_levi j _) hn
  have hn'' : h * (xUnit τ K j (s / ν) * n * (xUnit τ K j (s / ν))⁻¹) * h⁻¹ ∈ NegRad τ K j :=
    conj_mem_NegRad (torus_mem_levi hhT) hn'
  have hBS := triangular_borel_structure.{0, 0} τ K
  have hx : T0⁻¹ * xUnit τ K j (s / ν) * T0 ∈ posUnipotent τ K := by
    have := (Subgroup.mem_normalizer_iff.1 (hBS.2.2.1 (inv_mem hT)) (xUnit τ K j (s / ν))).1
      (xUnit_mem_pos j _)
    simpa using this
  refine ⟨yUnit τ K j (c / ν) * (h * (xUnit τ K j (s / ν) * n * (xUnit τ K j (s / ν))⁻¹) * h⁻¹),
    mul_mem (yUnit_mem_neg j _) (NegRad_le_neg j hn''),
    (T0⁻¹ * xUnit τ K j (s / ν) * T0) * U * (xUnit τ K j s)⁻¹,
    mul_mem (mul_mem hx hU) (inv_mem (xUnit_mem_pos j _)), ?_⟩
  have hcomm : h * T0 = T0 * h := torus_comm hhT hT
  calc xUnit τ K j s * (yUnit τ K j c * n * T0 * U) * (xUnit τ K j s)⁻¹
      = (xUnit τ K j s * yUnit τ K j c) * n * T0 * U * (xUnit τ K j s)⁻¹ := by group
    _ = (yUnit τ K j (c / ν) * h * xUnit τ K j (s / ν)) * n * T0 * U * (xUnit τ K j s)⁻¹ := by
        rw [e1]
    _ = yUnit τ K j (c / ν) * (h * (xUnit τ K j (s / ν) * n * (xUnit τ K j (s / ν))⁻¹) * h⁻¹) *
          (h * xUnit τ K j (s / ν) * T0) * U * (xUnit τ K j s)⁻¹ := by group
    _ = yUnit τ K j (c / ν) * (h * (xUnit τ K j (s / ν) * n * (xUnit τ K j (s / ν))⁻¹) * h⁻¹) *
          ((h * T0) * (T0⁻¹ * xUnit τ K j (s / ν) * T0)) * U * (xUnit τ K j s)⁻¹ := by group
    _ = _ := by rw [hcomm]; group

end CFSG.LeanEval.Ore.ExcResidue
