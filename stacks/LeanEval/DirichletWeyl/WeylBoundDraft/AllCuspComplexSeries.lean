module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspComplexLogPackets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPoincareFiniteKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspComplexSeries
open Complex MeasureTheory AllCuspComplexLogPackets AllCuspLogPackets CompactQuotientL2
open WeightedCompactPoincare EffectiveNebentypus CuspidalZeroMode
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The literal continuous full effective-group series of the actual complex seed. -/
def series (i : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) : UpperHalfPlane → ℂ :=
  wseries (character χ) (AllCuspComplexLogPackets.seed χ i g).val

lemma continuous_series (i : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) :
    Continuous (series χ i g) :=
  continuous_wseries _ (AllCuspComplexLogPackets.seed χ i g).property.1
    (AllCuspComplexLogPackets.seed χ i g).property.2.continuous

lemma automorphic (i : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (a : HyperbolicQuotient.effectiveGamma0 q) (z : UpperHalfPlane) :
    series χ i g (a • z)=character χ a * series χ i g z := wseries_smul _ _ a z

lemma memLp (i : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) :
    MemLp (series χ i g) 2 (volume.restrict (HyperbolicQuotient.gamma0Domain q)) :=
  CompactQuotientL2.wseries_memLp _ (norm_character χ)
    (AllCuspComplexLogPackets.seed χ i g).property.1
    (AllCuspComplexLogPackets.seed χ i g).property.2.continuous

/-- Global a.e. identification, transported from the actual fundamental domain by automorphy. -/
theorem representative_ae (i : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) :
    representative χ (AllCuspComplexLogPackets.packet χ i g)=ᵐ[volume] series χ i g := by
  apply (EquivariantDomainL2.ae_domain_iff (character χ)
    (representative_automorphic χ _) (automorphic χ i g)).mp
  exact (representative_ae_domain χ _).trans (memLp χ i g).coeFn_toLp

end DirichletWeylBound.AllCuspComplexSeries
