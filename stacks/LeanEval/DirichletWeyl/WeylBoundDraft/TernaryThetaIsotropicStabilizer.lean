module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaNilpotentCusp
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalCuspTranslations
public import LeanEval.DirichletWeyl.WeylBoundDraft.HorocycleFundamentalDomain

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaIsotropicStabilizer
open UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup MeasureTheory
open TernaryTraceZero TernaryThetaInvariant TernaryThetaDiscriminant TernaryThetaCosetKernel
open TernaryThetaPrincipalDomain TernaryThetaEffectiveOrbits TernaryThetaPrincipalInvariant
open PrincipalCuspTranslations HyperbolicQuotient CuspWidthArithmetic KloostermanCosets
open scoped MatrixGroups Pointwise

variable (N : ℕ) [NeZero N] (r : Residues N) (n : ℤ) (w : Fiber N r n)
  (σ : SL(2,ℤ)) (t : ℝ) (ht : t≠0)
  (hw : point N r w=conjugate (realMatrix σ) ![0,t,0])

include ht hw in
lemma projection_mem_iff (g : Gamma N) :
    projection N g ∈ MulAction.stabilizer (group N) w ↔
      mapGL ℝ g.val • CuspStabilizer.cusp σ = CuspStabilizer.cusp σ := by
  rw [←TernaryThetaNilpotentCusp.fixes_cusp_iff σ g.val ht,←hw]
  have he : point N r ((projection N g • w : Fiber N r n).val) =
      conjugate (realMatrix g.val) (point N r w) := by
    change point N r (effectiveReindex N r (projection N g) w) = _
    rw [effectiveReindex_projection,point_action]
  constructor
  · intro h
    rw [←he,(MulAction.mem_stabilizer_iff.mp h)]
  · intro h
    apply MulAction.mem_stabilizer_iff.mpr
    apply Subtype.ext
    apply point_injective N r
    exact he.trans h

/-- The actual principal translation power as an element of the actual vector stabilizer. -/
def power (k : ℤ) : MulAction.stabilizer (group N) w :=
  ⟨projection N ((PrincipalCuspTranslations.generator N σ)^k),
    (projection_mem_iff N r n w σ t ht hw _).mpr
      ((fixes_shape N σ _).mpr ⟨k,Or.inl rfl⟩)⟩

lemma power_zero : power N r n w σ t ht hw 0=1 := by
  apply Subtype.ext
  change projection N ((PrincipalCuspTranslations.generator N σ)^0)=1
  simp

lemma power_surjective : Function.Surjective (power N r n w σ t ht hw) := by
  intro g
  obtain ⟨a,ha⟩ := projection_surjective N g.val
  have hc : mapGL ℝ a.val • CuspStabilizer.cusp σ = CuspStabilizer.cusp σ := by
    apply (projection_mem_iff N r n w σ t ht hw a).mp
    rw [ha]
    exact g.property
  obtain ⟨k,hk|hk⟩ := (fixes_shape N σ a).mp hc
  all_goals
    refine ⟨k,Subtype.ext ?_⟩
    change projection N ((PrincipalCuspTranslations.generator N σ)^k)=g.val
    rw [←ha]
    apply Subtype.ext
    change effectiveProjection ((PrincipalCuspTranslations.generator N σ)^k).val=effectiveProjection a.val
    simp only [hk,effectiveProjection_neg]

lemma power_smul (k : ℤ) (z : ℍ) :
    power N r n w σ t ht hw k • (σ • z)=σ • (((k:ℝ)*(N:ℝ)) +ᵥ z) := by
  change ((PrincipalCuspTranslations.generator N σ)^k).val • (σ • z)=_
  rw [PrincipalCuspTranslations.generator_zpow,conjugateTranslation,
    mul_smul,mul_smul,inv_smul_smul]
  have he : translation ((N:ℤ)*k) • z = (((N:ℤ)*k:ℤ):ℝ) +ᵥ z := by
    rw [translation_eq_T_zpow]
    exact modular_T_zpow_smul z _
  rw [he]
  push_cast
  rw [mul_comm (N:ℝ)]

include ht hw in
/-- The full-height actual horocycle strip is a fundamental domain for the genuine
nonzero isotropic effective stabilizer, including all principal central-sign cases. -/
lemma fundamental : IsFundamentalDomain (MulAction.stabilizer (group N) w)
    (σ • HorocycleFundamentalDomain.strip (N:ℝ)) volume :=
  HorocycleFundamentalDomain.fundamental σ (N:ℝ) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
    (power N r n w σ t ht hw) (power_zero N r n w σ t ht hw)
    (power_surjective N r n w σ t ht hw) (power_smul N r n w σ t ht hw)

end DirichletWeylBound.TernaryThetaIsotropicStabilizer
