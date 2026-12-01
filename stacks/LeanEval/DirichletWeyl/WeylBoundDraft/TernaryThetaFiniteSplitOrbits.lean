module

public import LeanEval.DirichletWeyl.WeylBoundDraft.IntegralSplitFiniteOrbits
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedShearGeometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaFiniteSplitOrbits
open Matrix UpperHalfPlane MeasureTheory CongruenceSubgroup
open TernaryTraceZero TernaryThetaEffectiveOrbits TernaryThetaPrincipalDomain
open TernaryThetaRamifiedOddOrbitPeriods IntegralSplitFiniteOrbits
open scoped MatrixGroups
variable {q : ℕ} [NeZero q]

/-- Embed the original level-q² norm-one fiber in all integral norm-one matrices. -/
def embedding (w : Fiber (q*q) 0 1) : UnitFiber :=
  ⟨(TernaryThetaLattice.parameter (q*q) w).val,by
    have h := w.property
    rw [TernaryThetaZeroCoefficient.index_zero_coset] at h
    push_cast at h
    simp [TernaryThetaLattice.parameter,quadratic]
    linear_combination h⟩

lemma embedding_injective : Function.Injective (embedding (q:=q)) := by
  intro v w h
  have hh : (TernaryThetaLattice.parameter (q*q) v).val=
      (TernaryThetaLattice.parameter (q*q) w).val :=
    congrArg (fun z : UnitFiber=>z.val) h
  exact Subtype.ext (TernaryThetaLattice.parameter_injective (q*q) (Subtype.ext hh))

lemma embedding_action (g : Gamma (q*q)) (w : Fiber (q*q) 0 1) :
    embedding (projection (q*q) g • w)=g • embedding w := by
  apply Subtype.ext
  change (TernaryThetaLattice.parameter (q*q)
    (effectiveReindex (q*q) 0 (projection (q*q) g) w)).val=
      conjugate g.val (TernaryThetaLattice.parameter (q*q) w).val
  rw [effectiveReindex_projection]
  exact congrArg Subtype.val (parameter_reindex g w.val)

/-- The orbit embedding retains the actual effective principal-group quotient. -/
def orbitEmbedding : Orbits (q*q) 0 1 → MulAction.orbitRel.Quotient (Gamma (q*q)) UnitFiber :=
  Quotient.map embedding (by
    intro a b h
    obtain ⟨g,hg⟩ := h
    obtain ⟨u,rfl⟩ := projection_surjective (q*q) g
    refine ⟨u,?_⟩
    change u • embedding b=embedding a
    change projection (q*q) u • b=a at hg
    rw [←embedding_action,hg])

lemma orbitEmbedding_injective : Function.Injective (orbitEmbedding (q:=q)) := by
  intro a b
  refine Quotient.inductionOn₂ a b (fun u v huv=>?_) 
  obtain ⟨g,hg⟩ := Quotient.exact huv
  apply Quotient.sound
  refine ⟨projection (q*q) g,embedding_injective ?_⟩
  rw [embedding_action]
  exact hg

/-- The literal original norm-one effective orbit space is finite. -/
instance finite_orbits : Finite (Orbits (q*q) 0 1) := by
  let := IntegralSplitFiniteOrbits.finite_subgroup_orbits (Gamma (q*q))
  exact Finite.of_injective orbitEmbedding orbitEmbedding_injective

instance fintype_orbits : Fintype (Orbits (q*q) 0 1) := Fintype.ofFinite _

/-- All original norm-one orbits occur in a genuine finite sum, with original normalization. -/
lemma coefficient_finite_orbits (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (hI : ∀g : group (q*q),∀z : ℍ,F (g • z)=F z) (v : ℝ) (hv : 0<v) :
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 1 (TernaryThetaRamifiedOddLift.lift χ F) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*((v^(3/2:ℝ):ℝ):ℂ)*
        ∑o : Orbits (q*q) 0 1,orbitPeriod χ 1 F v o.out := by
  rw [coefficient_orbits χ 1 F hF hd hI v hv,tsum_fintype]

end DirichletWeylBound.TernaryThetaFiniteSplitOrbits
