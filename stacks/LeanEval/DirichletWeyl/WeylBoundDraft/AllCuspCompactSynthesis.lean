module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCriticalGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactSmoothL2Tests

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspCompactSynthesis
open Classical Complex MeasureTheory CompactQuotientL2 AllCuspLogPackets
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The existing compact smooth complex test space is the actual logarithmic seed space. -/
def test (g : CompactSmoothL2Tests.space) : AllCuspComplexLogPackets.Test := ⟨g.val,g.property⟩

lemma packet_add (i : SingularCusp χ) (g h : CompactSmoothL2Tests.space) :
    AllCuspComplexLogPackets.packet χ i (test (g+h))=
      AllCuspComplexLogPackets.packet χ i (test g)+AllCuspComplexLogPackets.packet χ i (test h) := by
  apply ext_inner_left ℂ
  intro F
  rw [inner_add_right,AllCuspComplexLogPackets.inner_packet,AllCuspComplexLogPackets.inner_packet,
    AllCuspComplexLogPackets.inner_packet]
  change (∫ r,(g.val r+h.val r)*AllCuspLogPairing.logMean χ F i r)=_
  simp only [add_mul]
  exact integral_add (AllCuspComplexLogPackets.integrable_pair χ F i (test g))
    (AllCuspComplexLogPackets.integrable_pair χ F i (test h))

lemma packet_smul (i : SingularCusp χ) (c : ℂ) (g : CompactSmoothL2Tests.space) :
    AllCuspComplexLogPackets.packet χ i (test (c•g))=c•AllCuspComplexLogPackets.packet χ i (test g) := by
  apply ext_inner_left ℂ
  intro F
  rw [inner_smul_right,AllCuspComplexLogPackets.inner_packet,AllCuspComplexLogPackets.inner_packet]
  change (∫ r,(c*g.val r)*AllCuspLogPairing.logMean χ F i r)=_
  simp only [mul_assoc,integral_const_mul]
  rfl

/-- Literal Poincare synthesis at one actual cusp, as a complex linear map. -/
def packetLinear (i : SingularCusp χ) : CompactSmoothL2Tests.space →ₗ[ℂ] DomainL2 q where
  toFun g := AllCuspComplexLogPackets.packet χ i (test g)
  map_add' := packet_add χ i
  map_smul' := packet_smul χ i

/-- Actual full-index compact wave operator in the original quotient Hilbert space. -/
def synthesis : (SingularCusp χ → CompactSmoothL2Tests.space) →ₗ[ℂ] DomainL2 q where
  toFun g := ∑ i : SingularCusp χ,packetLinear χ i (g i)
  map_add' g h := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' c g := by simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]

lemma synthesis_single (i : SingularCusp χ) (g : CompactSmoothL2Tests.space) :
    synthesis χ (Pi.single i g)=packetLinear χ i g := by
  simp only [synthesis,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji,map_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- The same full-index wave projected into the genuine original residual range. -/
def residual (hχ : χ^2≠1) : (SingularCusp χ → CompactSmoothL2Tests.space) →ₗ[ℂ]
    OriginalResidualProjection.residualSpace χ hχ where
  toFun g := ⟨OriginalResidualProjection.projection χ hχ (synthesis χ g),⟨synthesis χ g,rfl⟩⟩
  map_add' g h := by
    apply Subtype.ext
    change OriginalResidualProjection.projection χ hχ (synthesis χ (g+h))=_
    rw [map_add,map_add]
    rfl
  map_smul' c g := by
    apply Subtype.ext
    change OriginalResidualProjection.projection χ hχ (synthesis χ (c•g))=_
    rw [map_smul,map_smul]
    rfl

lemma residual_single (hχ : χ^2≠1) (i : SingularCusp χ) (g : CompactSmoothL2Tests.space) :
    residual χ hχ (Pi.single i g)=OriginalResidualGenerators.complexGenerator χ hχ i (test g) := by
  apply Subtype.ext
  change OriginalResidualProjection.projection χ hχ (synthesis χ (Pi.single i g))=_
  rw [synthesis_single]
  rfl

/-- The genuine compact full-index wave already has dense range in the original residual space.
This density is not a spectral isometry claim. -/
lemma denseRange_residual (hχ : χ^2≠1) : DenseRange (residual χ hχ) := by
  have hs : OriginalResidualGenerators.complexGenerators χ hχ ⊆ Set.range (residual χ hχ) := by
    rintro F ⟨i,g,rfl⟩
    let g' : CompactSmoothL2Tests.space := ⟨g.val,g.property⟩
    exact ⟨Pi.single i g',residual_single χ hχ i g'⟩
  have hspan : Submodule.span ℂ (OriginalResidualGenerators.complexGenerators χ hχ)≤
      LinearMap.range (residual χ hχ) := Submodule.span_le.mpr hs
  have hc := Submodule.topologicalClosure_mono hspan
  rw [OriginalResidualGenerators.complex_closure_span_top] at hc
  have he : (LinearMap.range (residual χ hχ)).topologicalClosure=⊤ := top_unique hc
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr he

end DirichletWeylBound.AllCuspCompactSynthesis
