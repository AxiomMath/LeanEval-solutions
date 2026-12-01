module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPacketGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalResidualGenerators

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspResidualGram
open Complex MeasureTheory AllCuspLogPackets CompactQuotientL2 OriginalResidualProjection
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)

lemma packet_orthogonal_cusp (i : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) :
    AllCuspComplexLogPackets.packet χ i g ∈ (CuspidalZeroModeClosed.closedSubmodule χ).toSubmoduleᗮ := by
  rw [← AllCuspComplexLogPackets.closure_span]
  exact (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨i,g,rfl⟩)

lemma cuspProjection_packet (i : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) :
    cuspProjection χ (AllCuspComplexLogPackets.packet χ i g)=0 := by
  change ((CuspidalZeroModeClosed.closedSubmodule χ).toSubmodule.orthogonalProjectionOnto
    (AllCuspComplexLogPackets.packet χ i g)).val=0
  rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (packet_orthogonal_cusp χ i g)]
  rfl

lemma projection_packet (i : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) :
    projection χ hχ (AllCuspComplexLogPackets.packet χ i g)=
      AllCuspComplexLogPackets.packet χ i g -
        OriginalFrickeChannel.projection χ hχ (AllCuspComplexLogPackets.packet χ i g) := by
  change AllCuspComplexLogPackets.packet χ i g - cuspProjection χ (AllCuspComplexLogPackets.packet χ i g) - _=_
  rw [cuspProjection_packet,sub_zero]
  rfl

/-- Actual residual kernel after removing exactly the genuine selected-channel pairing. -/
def gram (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) : ℂ :=
  AllCuspPacketGram.gram χ i j g h - inner ℂ
    (OriginalFrickeChannel.projection χ hχ (AllCuspComplexLogPackets.packet χ i g))
    (OriginalFrickeChannel.projection χ hχ (AllCuspComplexLogPackets.packet χ j h))

/-- The actual Q-projected Gram, using Q's proved selfadjoint idempotence and cusp annihilation. -/
theorem gram_eq_inner (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) :
    gram χ hχ i j g h=inner ℂ
      (projection χ hχ (AllCuspComplexLogPackets.packet χ i g))
      (projection χ hχ (AllCuspComplexLogPackets.packet χ j h)) := by
  let F := AllCuspComplexLogPackets.packet χ i g
  let G := AllCuspComplexLogPackets.packet χ j h
  have he : inner ℂ (projection χ hχ F) (projection χ hχ G)=inner ℂ F (projection χ hχ G) :=
    (symmetric χ hχ F (projection χ hχ G)).trans
      (congrArg (fun v => inner ℂ F v) (idempotent χ hχ G))
  have hs : inner ℂ (OriginalFrickeChannel.projection χ hχ F) (OriginalFrickeChannel.projection χ hχ G)=
      inner ℂ F (OriginalFrickeChannel.projection χ hχ G) :=
    (IsometricChannelProjection.inner_projected (OriginalFrickeChannel.channel χ hχ) F G).trans
      (IsometricChannelProjection.inner_projection (OriginalFrickeChannel.channel χ hχ) F G).symm
  calc
    _ = inner ℂ F G - inner ℂ F (OriginalFrickeChannel.projection χ hχ G) :=
      congrArg₂ (·-·) (AllCuspPacketGram.gram_eq_inner χ i j g h) hs
    _ = inner ℂ F (G-OriginalFrickeChannel.projection χ hχ G) := (inner_sub_right _ _ _).symm
    _ = inner ℂ F (projection χ hχ G) := congrArg (fun v => inner ℂ F v) (projection_packet χ hχ j h).symm
    _ = _ := he.symm

/-- The same scalar Gram is the pairing of the frozen genuine residual generators. -/
theorem gram_eq_generator_inner (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) :
    gram χ hχ i j g h=inner ℂ (OriginalResidualGenerators.complexGenerator χ hχ i g)
      (OriginalResidualGenerators.complexGenerator χ hχ j h) := gram_eq_inner χ hχ i j g h

/-- The subtracted selected term has its already established exact dt/(2*pi) density. -/
theorem gram_eq_spectral_subtraction (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) :
    gram χ hχ i j g h=AllCuspPacketGram.gram χ i j g h -
      (2*Real.pi)⁻¹ • ∫ t : ℝ, inner ℂ
        (OriginalFrickeChannel.standardTransform χ hχ (AllCuspComplexLogPackets.packet χ i g) t)
        (OriginalFrickeChannel.standardTransform χ hχ (AllCuspComplexLogPackets.packet χ j h) t) := by
  rw [gram,OriginalFrickeChannel.integral_inner]

theorem hermitian (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) :
    conj (gram χ hχ i j g h)=gram χ hχ j i h g := by
  rw [gram_eq_inner,gram_eq_inner,inner_conj_symm]

/-- Every finite scalar Gram quadratic form is the actual inner product of the packet sum. -/
theorem quadratic_eq_inner {κ : Type*} (s : Finset κ) (c : κ → ℂ)
    (i : κ → SingularCusp χ) (g : κ → AllCuspComplexLogPackets.Test) :
    (∑ a ∈ s, ∑ b ∈ s, conj (c a)*c b*gram χ hχ (i a) (i b) (g a) (g b))=inner ℂ (∑ a ∈ s, c a • projection χ hχ (AllCuspComplexLogPackets.packet χ (i a) (g a))) (∑ a ∈ s, c a • projection χ hχ (AllCuspComplexLogPackets.packet χ (i a) (g a))) := by
  simp only [gram_eq_inner]
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro a ha
  rw [inner_smul_left,inner_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [inner_smul_right]
  ring

/-- The real quadratic form is exactly the squared norm of the actual packet sum. -/
theorem quadratic_re_eq_norm_sq {κ : Type*} (s : Finset κ) (c : κ → ℂ)
    (i : κ → SingularCusp χ) (g : κ → AllCuspComplexLogPackets.Test) :
    (∑ a ∈ s, ∑ b ∈ s, conj (c a)*c b*gram χ hχ (i a) (i b) (g a) (g b)).re=‖∑ a ∈ s, c a • projection χ hχ (AllCuspComplexLogPackets.packet χ (i a) (g a))‖^2 := by
  rw [quadratic_eq_inner]
  exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm

/-- Positive semidefiniteness for every finite complex coefficient family. -/
theorem quadratic_nonneg {κ : Type*} (s : Finset κ) (c : κ → ℂ)
    (i : κ → SingularCusp χ) (g : κ → AllCuspComplexLogPackets.Test) :
    0≤(∑ a ∈ s, ∑ b ∈ s, conj (c a)*c b*gram χ hχ (i a) (i b) (g a) (g b)).re := by
  rw [quadratic_re_eq_norm_sq]
  exact sq_nonneg _

end DirichletWeylBound.AllCuspResidualGram
