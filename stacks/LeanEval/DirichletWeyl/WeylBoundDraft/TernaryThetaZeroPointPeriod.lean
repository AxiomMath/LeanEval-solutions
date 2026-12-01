module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOrbitPeriods

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaZeroPointPeriod
open UpperHalfPlane Complex MeasureTheory Set
open TernaryTraceZero TernaryThetaDiscriminant TernaryThetaCosetKernel
open TernaryThetaPrincipalDomain TernaryThetaEffectiveOrbits TernaryThetaFiberPeriods
open TernaryThetaOrbitPeriods TernaryThetaDomainPairing TernaryThetaCuspPairing

variable (N : ℕ) [NeZero N] (r : Residues N) (n : ℤ) (w : Fiber N r n)
  (hw : point N r w=0)

include hw in
lemma fixed (g : group N) : g • w=w := by
  obtain ⟨a,rfl⟩ := projection_surjective N g
  apply Subtype.ext
  apply point_injective N r
  change point N r (effectiveReindex N r (projection N a) w)=point N r w
  rw [effectiveReindex_projection,TernaryThetaPrincipalInvariant.point_action,hw]
  ext i
  fin_cases i <;> simp [conjugate]

include hw in
lemma stabilizer : MulAction.stabilizer (group N) w=⊤ := by
  ext g
  simp only [MulAction.mem_stabilizer_iff,Subgroup.mem_top,iff_true]
  exact fixed N r n w hw g

omit [NeZero N] in
include hw in
lemma vector_period (F : ℍ → ℂ) (v : ℝ) :
    vectorPeriod N F r v w=∫z in domain N, star (F z) := by
  simp [vectorPeriod,gaussian,hw,TernaryThetaMajorant.majorant,TernaryThetaMajorant.base,conjugate]

include hw in
/-- Any actual coset point equal to zero contributes precisely the original mean,
with no hidden central multiplicity from the effective stabilizer. -/
lemma orbit_period (F : ℍ → ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
    (hI : ∀ (g : group N) (z : ℍ), F (g • z)=F z) (v : ℝ) (hv : 0<v) :
    orbitPeriod N r n F v w=∫z in domain N, star (F z) := by
  classical
  let : Subsingleton (group N ⧸ MulAction.stabilizer (group N) w) := by
    exact QuotientGroup.subsingleton_iff.mpr (stabilizer N r n w hw)
  rw [(TernaryThetaOrbitPeriods.orbit_period N r n F hF hd hI w v hv).2]
  rw [tsum_eq_single (QuotientGroup.mk (1:group N))]
  · have he : cosetVector N r n w (QuotientGroup.mk (1:group N))=w := by
      simp only [cosetVector,MulAction.ofQuotientStabilizer_mk,one_smul]
    rw [he,vector_period N r n w hw]
  · intro b hb
    exact (hb (Subsingleton.elim _ _)).elim

end DirichletWeylBound.TernaryThetaZeroPointPeriod
