module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspLogDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspLogPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspComplexLogPackets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspConstantMonodromy
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProjectedGeneratorDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalResidualProjection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalResidualGenerators
open Complex CompactQuotientL2 CompactLogCuspTests AllCuspLogPackets OriginalResidualProjection
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)

/-- Actual residual images of the true finite-atlas compact-log generators, in the original space. -/
def ambientPackets : Set (DomainL2 q) := projection χ hχ '' AllCuspLogDensity.packets χ

/-- Exact ambient closed-span identity for the actual Q-projected all-cusp family. -/
theorem ambient_closure_span : (Submodule.span ℂ (ambientPackets χ hχ)).topologicalClosure =
    (residualSpace χ hχ).toSubmodule := by
  apply ProjectedGeneratorDensity.closure_span_image (projection χ hχ) (isIdempotent χ hχ)
    (AllCuspLogDensity.packets χ)
  rintro F ⟨G,rfl⟩
  rw [AllCuspLogDensity.closure_span, ← OriginalIncompleteCompleteness.incompleteSpan_eq]
  exact mem_incompleteSpan χ hχ G

/-- A genuine all-cusp residual generator as an element of the actual closed residual Hilbert space. -/
def generator (i : SingularCusp χ) (g : Test) : residualSpace χ hχ :=
  ⟨projection χ hχ (packet χ i g), ⟨packet χ i g,rfl⟩⟩

lemma generator_val (i : SingularCusp χ) (g : Test) :
    (generator χ hχ i g).val=projection χ hχ (packet χ i g) := rfl

lemma generator_cusp_zero (i : SingularCusp χ) (g : Test) :
    cuspProjection χ (generator χ hχ i g).val=0 := cusp_projection_zero χ hχ _

lemma generator_selected_zero (i : SingularCusp χ) (g : Test) :
    OriginalFrickeChannel.projection χ hχ (generator χ hχ i g).val=0 := channel_projection_zero χ hχ _

/-- The actual generator set inside the original residual range. -/
def generators : Set (residualSpace χ hχ) := {F | ∃ i : SingularCusp χ, ∃ g : Test, F=generator χ hχ i g}

/-- No nonzero original residual vector is orthogonal to all actual projected generators. -/
theorem annihilator_iff (F : residualSpace χ hχ) :
    (∀ u ∈ generators χ hχ, inner ℂ F u=0) ↔ F=0 := by
  constructor
  · intro h
    have hf := (mem_residualSpace_iff χ hχ F.val).mp F.property
    have hp : ∀ v ∈ AllCuspLogDensity.packets χ, inner ℂ F.val v=0 := by
      rintro v ⟨i,g,rfl⟩
      have hz := h (generator χ hχ i g) ⟨i,g,rfl⟩
      change inner ℂ F.val (projection χ hχ (packet χ i g))=0 at hz
      have he : inner ℂ (projection χ hχ F.val) (packet χ i g) =
          inner ℂ F.val (projection χ hχ (packet χ i g)) := symmetric χ hχ F.val (packet χ i g)
      rw [hf] at he
      exact he.trans hz
    have hc := (AllCuspLogDensity.annihilator_iff χ F.val).mp hp
    have hz := orthogonal_cusp χ hχ F.val F.val hc
    rw [hf] at hz
    apply Subtype.ext
    exact (inner_self_eq_zero (𝕜:=ℂ)).mp hz
  · rintro rfl u hu
    exact inner_zero_left u

/-- The projected all-cusp family has dense complex linear span in the actual residual space. -/
theorem closure_span_top : (Submodule.span ℂ (generators χ hχ)).topologicalClosure=⊤ := by
  have h := ClosedSpanAnnihilator.closure_eq_orthogonal (generators χ hχ)
    (⊥ : Submodule ℂ (residualSpace χ hχ)) (fun F => by
      rw [Submodule.mem_bot]
      exact annihilator_iff χ hχ F)
  simpa only [Submodule.bot_orthogonal_eq_top] using h

lemma dense_span : Dense (Submodule.span ℂ (generators χ hχ) : Set (residualSpace χ hχ)) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr (closure_span_top χ hχ)

/-- The same actual projection applied to arbitrary complex compact-log cusp packets. -/
def complexGenerator (i : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) : residualSpace χ hχ :=
  ⟨projection χ hχ (AllCuspComplexLogPackets.packet χ i g),
    ⟨AllCuspComplexLogPackets.packet χ i g,rfl⟩⟩

def complexGenerators : Set (residualSpace χ hχ) :=
  {F | ∃ i : SingularCusp χ, ∃ g : AllCuspComplexLogPackets.Test, F=complexGenerator χ hχ i g}

lemma generators_subset_complex : generators χ hχ ⊆ complexGenerators χ hχ := by
  rintro F ⟨i,g,rfl⟩
  refine ⟨i,AllCuspComplexLogPackets.ofReal g,?_⟩
  apply Subtype.ext
  change projection χ hχ (packet χ i g) =
    projection χ hχ (AllCuspComplexLogPackets.packet χ i (AllCuspComplexLogPackets.ofReal g))
  rw [AllCuspComplexLogPackets.packet_ofReal]

/-- The full complex all-cusp family densely spans the actual residual Hilbert space. -/
theorem complex_closure_span_top :
    (Submodule.span ℂ (complexGenerators χ hχ)).topologicalClosure=⊤ := by
  apply top_unique
  rw [← closure_span_top χ hχ]
  exact Submodule.topologicalClosure_mono (Submodule.span_mono (generators_subset_complex χ hχ))

lemma complex_dense_span :
    Dense (Submodule.span ℂ (complexGenerators χ hχ) : Set (residualSpace χ hχ)) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr (complex_closure_span_top χ hχ)

end DirichletWeylBound.OriginalResidualGenerators
