module

public import CFSG.LocalAnalysis.ComponentClassification.HarrisLitHinOIdx
public import CFSG.GroupTheory.WeirSylow.UniqueE27Orthogonal
public import CFSG.GroupTheory.WeirSylow.OrthogonalTypes
public import CFSG.ClassicalGroups.Orthogonal.CharTwoReflectGen
public import CFSG.Open.StatedDefs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthCosets

/-!
# The index of `Ω(Q)` in the isometry group is at most `4`

For the corpus quadratic forms `StatedQuadPlus`, `StatedQuadMinus`, `StatedQuadOdd`
(in the ranges used by `StatedLieAdmissible`) the commutator subgroup `StatedOmega Q` of
`isometryCore Q` has relative index at most `4` (`statedOmega_relIndex_le_quadPlus` etc.).

The proof transports to `TauCeti.QuadraticMap.orthogonalGroup`: in odd characteristic we use
`relIndex_omega_eq_four` (index exactly `4`); in characteristic `2` the commutator subgroup is the
elementary group, of index `≤ 2` (reflection coset representatives).

Blueprint node: step G (`ClassNum/OmegaIndex.lean`, "`|O : Ω| ≤ 4`, all characteristics") of
`BLUEPRINT-ClassNumber.md`, used in `Groups.lean` to pass from `O(Q)` to `Ω(Q)` via
`k(H) ≤ |G : H| k(G)`.  Main results: `statedOmega_relIndex_le_quadPlus`, `…_quadMinus`,
`…_quadOdd`.

Reference: the index statement for `Ω` is classical (see, e.g., Kleidman–Liebeck, *The
subgroup structure of the finite classical groups*, LMS Lecture Note 129); it is an input to the
bound used in Nikolov–Segal, Ann. of Math. 165 (2007), arXiv:1102.3037.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1.ClassNum

open Subgroup CFSG.ClassicalGroups.Orthogonal CFSG.ClassicalInvolution
  CFSG.ComponentClassification.HarrisLit.Hin CFSG.LieType.Universal.Spin CFSG.Open
  CFSG.ComponentClassification.CatalogueBOrthogonalPointData

section Abstract

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Q : QuadraticForm K V}

/-- In characteristic `2` (dimension `≥ 6`), the elementary group has index `≤ 2` in `O(Q)`. -/
theorem relIndex_commutator_orthogonalGroup_le_four_charTwo [CharP K 2]
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) (h6 : 6 ≤ Module.finrank K V)
    (hP : ThreePairs Q) :
    (⁅TauCeti.QuadraticMap.orthogonalGroup Q, TauCeti.QuadraticMap.orthogonalGroup Q⁆).relIndex
      (TauCeti.QuadraticMap.orthogonalGroup Q) ≤ 4 := by
  classical
  obtain ⟨P₁, P₂, P₃, h₁₂, h₁₃, h₂₃⟩ := hP
  set O := TauCeti.QuadraticMap.orthogonalGroup Q with hO
  set E := elementaryGroup Q with hE
  have hgen := orthogonalGroup_eq_closure_reflect_of_finite hQ h6
  have hcomm : ⁅O, O⁆ = E := by
    refine commutator_orthogonalGroup_eq_of_le_closure hQ h₁₂ h₁₃ h₂₃ ?_
    rw [hgen]
    exact Subgroup.closure_mono (fun x ⟨v, _, hv⟩ => Or.inl ⟨v, hv⟩)
  rw [hcomm]
  have ht : Q (P₁.e + (1 : K) • P₁.f) = 1 := map_hypPair_add_smul P₁ 1
  have hEO : E ≤ O := elementaryGroup_le_orthogonalGroup Q
  have hN : (E.subgroupOf O).Normal := elementaryGroup_subgroupOf_normal Q
  have hrel : E.relIndex O = (E.subgroupOf O).index := rfl
  rw [hrel]
  let s : O := ⟨reflect Q (P₁.e + (1 : K) • P₁.f), reflect_mem_orthogonalGroup Q _⟩
  have hsurj : Function.Surjective
      (fun b : Bool => (QuotientGroup.mk (if b then 1 else s) : O ⧸ E.subgroupOf O)) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨r, hr, hgr⟩ := NikolovSegal.Quasisimple.LargeField.AutForm.af_orth_cosets_charTwo
        hQ h6 h₁₂ ht g
      rcases hr with rfl | rfl
      · refine ⟨true, ?_⟩
        simp only [if_true]
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
        simpa using hgr
      · refine ⟨false, ?_⟩
        simp only [Bool.false_eq_true, if_false]
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
        have hrO : reflect Q (P₁.e + (1 : K) • P₁.f) ∈ O := reflect_mem_orthogonalGroup Q _
        have := conj_mem_elementaryGroup (O.inv_mem hrO) hgr
        simpa [s, mul_assoc] using this
  have := Nat.card_le_card_of_surjective _ hsurj
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
  rw [Subgroup.index]
  omega

/-- `[O,O]` has relative index `≤ 4` in `O(Q)` (odd characteristic with three orthogonal hyperbolic
pairs, or characteristic `2` with `dim ≥ 6`). -/
theorem relIndex_commutator_orthogonalGroup_le_four
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) (hP : ThreePairs Q)
    (h : (2 : K) ≠ 0 ∨ (CharP K 2 ∧ 6 ≤ Module.finrank K V)) :
    (⁅TauCeti.QuadraticMap.orthogonalGroup Q, TauCeti.QuadraticMap.orthogonalGroup Q⁆).relIndex
      (TauCeti.QuadraticMap.orthogonalGroup Q) ≤ 4 := by
  rcases h with h2 | ⟨hc, h6⟩
  · exact (relIndex_omega_eq_four h2 hQ hP).le
  · exact relIndex_commutator_orthogonalGroup_le_four_charTwo hQ h6 hP

end Abstract

section Transport

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Finite K]

/-- Transport of the bound from `O(Q)` to the matrix model. -/
theorem statedOmega_relIndex_le_of_orthogonalGroup {Q : QuadraticForm K (ι → K)}
    (h : (⁅TauCeti.QuadraticMap.orthogonalGroup Q, TauCeti.QuadraticMap.orthogonalGroup Q⁆).relIndex
      (TauCeti.QuadraticMap.orthogonalGroup Q) ≤ 4) :
    (StatedOmega (⇑Q)).relIndex (CFSG.MatrixModel.isometryCore (⇑Q)) ≤ 4 := by
  have hC : CFSG.MatrixModel.isometryCore (⇑Q) =
      (TauCeti.QuadraticMap.orthogonalGroup Q).map (toLinEquiv ι K).symm.toMonoidHom := by
    refine (closure_isometries_eq_comap rfl).trans ?_
    exact (Subgroup.comap_equiv_eq_map_symm (toLinEquiv ι K) _)
  have hΩ : StatedOmega (⇑Q) = ⁅CFSG.MatrixModel.isometryCore (⇑Q),
      CFSG.MatrixModel.isometryCore (⇑Q)⁆ := rfl
  rw [hΩ]
  rw [hC]
  rw [← Subgroup.map_commutator,
    Subgroup.relIndex_map_map_of_injective _ _ (MulEquiv.injective _)]
  exact h

end Transport

section Main

variable (K : Type) [Field K] [Finite K]

private theorem charP_two_of_two_eq_zero (h : (2 : K) = 0) : CharP K 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h

/-- `|O⁺_{2n}(K) : Ω⁺_{2n}(K)| ≤ 4` for `n ≥ 4`. -/
theorem statedOmega_relIndex_le_quadPlus {n : ℕ} (hn : 4 ≤ n) :
    (StatedOmega (StatedQuadPlus n K)).relIndex
      (CFSG.MatrixModel.isometryCore (StatedQuadPlus n K)) ≤ 4 := by
  rw [← coe_quadPlus n K]
  refine statedOmega_relIndex_le_of_orthogonalGroup ?_
  have hdim : Module.finrank K (Fin n ⊕ Fin n → K) = 2 * n := by
    simp [Module.finrank_fintype_fun_eq_card]; omega
  refine relIndex_commutator_orthogonalGroup_le_four (nondegenerate_polarBilin_quadPlus n K)
    (ThreePairs.map (coordinatePlusIsometry n K).symm (threePairs_coordinateQuadPlus K (by omega)))
    ?_
  by_cases h2 : (2 : K) = 0
  · exact Or.inr ⟨charP_two_of_two_eq_zero K h2, by omega⟩
  · exact Or.inl h2

/-- `|O⁻_{2n}(K) : Ω⁻_{2n}(K)| ≤ 4` for `n ≥ 4`. -/
theorem statedOmega_relIndex_le_quadMinus {n : ℕ} (hn : 4 ≤ n) {b c : K}
    (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    (StatedOmega (StatedQuadMinus n K b c)).relIndex
      (CFSG.MatrixModel.isometryCore (StatedQuadMinus n K b c)) ≤ 4 := by
  rw [← coe_quadMinus n K b c]
  refine statedOmega_relIndex_le_of_orthogonalGroup ?_
  have hdim : Module.finrank K (Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2 → K) = 2 * n :=
    CFSG.GroupTheory.WeirSylow.finrank_quadMinus_space (by omega)
  refine relIndex_commutator_orthogonalGroup_le_four
    (nondegenerate_polarBilin_quadMinus_of_finite n K hbc)
    (ThreePairs.map (coordinateMinusIsometry n K (by omega) b c).symm
      (threePairs_coordinateQuadMinus K hn b c)) ?_
  by_cases h2 : (2 : K) = 0
  · exact Or.inr ⟨charP_two_of_two_eq_zero K h2, by omega⟩
  · exact Or.inl h2

/-- `|O_{2n+1}(K) : Ω_{2n+1}(K)| ≤ 4` for `n ≥ 3` and `K` of odd characteristic. -/
theorem statedOmega_relIndex_le_quadOdd {n : ℕ} (hn : 3 ≤ n) (h2 : (2 : K) ≠ 0) :
    (StatedOmega (StatedQuadOdd n K)).relIndex
      (CFSG.MatrixModel.isometryCore (StatedQuadOdd n K)) ≤ 4 := by
  rw [← coe_quadOdd n K]
  refine statedOmega_relIndex_le_of_orthogonalGroup ?_
  exact relIndex_commutator_orthogonalGroup_le_four (nondegenerate_polarBilin_quadOdd n K h2)
    (ThreePairs.map (coordinateOddIsometry n K).symm (threePairs_coordinateQuadOdd K hn))
    (Or.inl h2)

end Main

end NikolovSegal.KeyThm.T1.ClassNum
