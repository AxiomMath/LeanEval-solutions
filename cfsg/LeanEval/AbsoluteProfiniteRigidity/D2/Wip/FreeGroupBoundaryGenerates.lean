module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeGroupCosetFoxDerivative
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.NielsenShortPair

@[expose] public section

/-! A subgroup containing the standard boundary as one of its commutators
contains both standard generators. This proves the converse Nielsen criterion
without a Nielsen-reduction theorem. -/

namespace Submission.FreeGroupBoundaryGenerates

open Submission.FreeGroupCosetFoxDerivative
open Submission.NielsenShortPair
open Submission.NielsenPairMoves
open scoped commutatorElement
open Classical

noncomputable section

abbrev F₂ := FreeGroup (Fin 2)

theorem smul_base_eq_iff (H : Subgroup F₂) (g : F₂) :
    g • base H = base H ↔ g ∈ H := by
  change (g • QuotientGroup.mk 1 : F₂ ⧸ H) = QuotientGroup.mk 1 ↔ g ∈ H
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
  simp

/-- The a-coordinate of the boundary derivative detects `a*b*a⁻¹`. -/
theorem boundary_derivative_a (H : Subgroup F₂) :
    derivative H 0 ⁅generatorA, generatorB⁆ (base H) =
      1 - if generatorA * generatorB * generatorA⁻¹ ∈ H then 1 else 0 := by
  have he : FreeGroup.of (0 : Fin 2) * ((FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹) =
      (generatorA * generatorB * generatorA⁻¹)⁻¹ := by
    simp [generatorA, generatorB, mul_assoc]
  have hm : FreeGroup.of (0 : Fin 2) * ((FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹) ∈ H ↔
      generatorA * generatorB * generatorA⁻¹ ∈ H := by
    rw [he, Subgroup.inv_mem_iff]
  simp [commutatorElement_def, derivative_mul, derivative_inv,
    generatorA, generatorB, derivative_of, ← mul_smul, smul_base_eq_iff,
    hm, sub_eq_add_neg]
  rfl

/-- If the boundary belongs to H, its b-coordinate detects `a`. -/
theorem boundary_derivative_b (H : Subgroup F₂)
    (hc : ⁅generatorA, generatorB⁆ ∈ H) :
    derivative H 1 ⁅generatorA, generatorB⁆ (base H) =
      (if generatorA ∈ H then 1 else 0) - 1 := by
  have he : FreeGroup.of (1 : Fin 2) *
      (FreeGroup.of 0 * ((FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹)) =
      ⁅generatorA, generatorB⁆⁻¹ := by
    simp [generatorA, generatorB, commutatorElement_def, mul_assoc]
  have hm : FreeGroup.of (1 : Fin 2) *
      (FreeGroup.of 0 * ((FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹)) ∈ H := by
    rw [he]
    exact H.inv_mem hc
  simp [commutatorElement_def, derivative_mul, derivative_inv,
    generatorA, generatorB, derivative_of, ← mul_smul, smul_base_eq_iff,
    hm, sub_eq_add_neg]
  rfl

/-- The standard boundary cannot be a subgroup commutator in a proper subgroup. -/
theorem subgroup_eq_top_of_boundary_commutator (H : Subgroup F₂)
    {x y : F₂} (hx : x ∈ H) (hy : y ∈ H)
    (hcomm : ⁅x, y⁆ = ⁅generatorA, generatorB⁆) : H = ⊤ := by
  have hc : ⁅generatorA, generatorB⁆ ∈ H := by
    rw [← hcomm, commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)) (H.inv_mem hy)
  have hb := derivative_commutator_of_mem H 1 hx hy
  rw [hcomm, boundary_derivative_b H hc] at hb
  have ha : generatorA ∈ H := by
    by_contra ha
    simp [ha] at hb
  have ha' := derivative_commutator_of_mem H 0 hx hy
  rw [hcomm, boundary_derivative_a H] at ha'
  have hab : generatorA * generatorB * generatorA⁻¹ ∈ H := by
    by_contra hab
    simp [hab] at ha'
  have hb' : generatorB ∈ H := by
    have hm := H.mul_mem (H.mul_mem (H.inv_mem ha) hab) ha
    simpa [mul_assoc] using hm
  apply top_unique
  rw [← standardPair_generates]
  exact (Subgroup.closure_le H).mpr (by
    intro z hz
    change z ∈ H
    rcases Set.mem_insert_iff.mp hz with hz | hz
    · rw [hz]
      exact ha
    · rw [Set.mem_singleton_iff.mp hz]
      exact hb')

/-- The exact boundary equation forces the pair to generate F₂. -/
theorem generates_of_commutator_eq_boundary (x y : F₂)
    (hcomm : ⁅x, y⁆ = ⁅generatorA, generatorB⁆) :
    Subgroup.closure ({x, y} : Set F₂) = ⊤ :=
  subgroup_eq_top_of_boundary_commutator _ (mem_generatedPair_left x y)
    (mem_generatedPair_right x y) hcomm

/-- Conjugating the boundary equation does not change whether the pair
fills the ambient free group. -/
theorem generates_of_commutator_isConj_boundary (x y : F₂)
    (hcomm : IsConj ⁅x, y⁆ ⁅generatorA, generatorB⁆) :
    Subgroup.closure ({x, y} : Set F₂) = ⊤ := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hcomm
  have he : ⁅g * x * g⁻¹, g * y * g⁻¹⁆ = ⁅generatorA, generatorB⁆ := by
    rw [← conjugate_commutatorElement]
    exact hg
  have ht := generates_of_commutator_eq_boundary (g * x * g⁻¹) (g * y * g⁻¹) he
  apply Subgroup.map_injective (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective
  rw [Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective,
    MonoidHom.map_closure, Set.image_pair]
  exact ht

/-- Full converse Nielsen criterion: either boundary orientation forces
the pair to generate the rank-two free group. -/
theorem generates_of_commutator_unorientedConj_boundary (x y : F₂)
    (hcomm : UnorientedConj ⁅x, y⁆ ⁅generatorA, generatorB⁆) :
    Subgroup.closure ({x, y} : Set F₂) = ⊤ := by
  rcases hcomm with hcomm | hcomm
  · exact generates_of_commutator_isConj_boundary x y hcomm
  · have hinv : IsConj ⁅y, x⁆ ⁅generatorA, generatorB⁆ := by
      simpa using isConj_inv hcomm
    simpa only [Set.pair_comm] using generates_of_commutator_isConj_boundary y x hinv

end

end Submission.FreeGroupBoundaryGenerates
