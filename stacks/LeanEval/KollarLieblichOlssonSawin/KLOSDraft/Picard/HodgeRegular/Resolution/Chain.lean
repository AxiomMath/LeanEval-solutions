module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Hodge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.NormalizedBlowUps
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.ExcellentLocalResolution
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.LipmanEquivalence
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Lipman.NormalSurfaceAssembly
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Lipman.ExcellentStalks
public import StacksFrontier.AlgebraicGeometry.NormalizationQuotient.Defs

set_option maxSynthPendingDepth 3

/-!
# Node H1, step R1: a normal projective surface has a resolution by normalized blow-ups
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS.HodgeRes

theorem eq_two_of_le_two_of_not_le_one (a : WithBot ℕ∞) (h2 : a ≤ 2) (h1 : ¬ a ≤ 1) : a = 2 := by
  induction a using WithBot.recBotCoe with
  | bot => simp at h1
  | coe a =>
    induction a using ENat.recTopCoe with
    | top => exact absurd h2 (by norm_cast)
    | coe n =>
      have h2'' : (n : ℕ∞) ≤ 2 := by simpa using h2
      have h1'' : ¬ (n : ℕ∞) ≤ 1 := by simpa using h1
      have h2' : n ≤ 2 := by exact_mod_cast h2''
      have h1' : ¬ n ≤ 1 := by exact_mod_cast h1''
      have : n = 2 := by omega
      subst this; rfl

private theorem isRegularLocalRing_of_normal_isDomain_dim_le_one
    (B : Type u) [CommRing B] [IsNoetherianRing B] [IsLocalRing B] [IsDomain B]
    (hnormal : IsIntegrallyClosed B) (hdim : ringKrullDim B ≤ 1) :
    IsRegularLocalRing B := by
  by_cases hfield : IsField B
  · let : Field B := hfield.toField
    infer_instance
  · have : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr hdim
    have hdimone : ringKrullDim B = 1 :=
      (ringKrullDim_eq_one_iff_of_isLocalRing_isDomain).2 ⟨hfield, fun a ha => by
        rw [Ideal.radical_eq_sInf]
        apply le_sInf
        intro J hJ
        have haJ : a ∈ J := hJ.1 (Ideal.subset_span (by simp))
        have hJne : J ≠ ⊥ := fun he => ha (by simpa [he] using haJ)
        exact (IsLocalRing.eq_maximalIdeal (hJ.2.isMaximal_of_ne_bot hJne)).ge⟩
    have hinput : IsNoetherianRing B ∧ IsLocalRing B ∧ IsDomain B ∧
        IsIntegrallyClosed B ∧ ringKrullDim B = 1 :=
      ⟨inferInstance, inferInstance, inferInstance, hnormal, hdimone⟩
    have hout : IsRegularLocalRing B ∧ ringKrullDim B = 1 :=
      ((isDiscreteValuationRing_tfae B).out 5 3).mp hinput
    exact hout.1

/-- **R1.** A normal projective surface over a field has a resolution by normalized blow-ups
(Lipman; Stacks 0BGM/0BGP, globalized over the finitely many singular points). -/
theorem hasResolutionByNormalizedBlowUps_of_npVar {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} (hX : NPVar X k f) [IsIntegral X] [IsNoetherian X]
    (hdim : topologicalKrullDim X = 2) : HasResolutionByNormalizedBlowUps X := by
  have hN : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have := locallyOfFiniteType_of_isProjectiveHom hX.proj
  have hexc : IsExcellent k := isExcellent_of_standard_classes_and_finiteType.{u, u}.1 k
  have hfin := finite_singularLocus_of_locallyOfFiniteType_of_isExcellent hexc f hdim.le
  refine hasResolutionByNormalizedBlowUps_of_isNormal_of_singularLocus X hdim hfin ?_
  intro x hx
  have hst := (isNormal_iff_stalk_normal X).mp hN x
  have : IsLocallyNoetherian X := inferInstance
  have hexcx := isExcellent_stalk_of_locallyOfFiniteType hexc f x
  have : IsNoetherianRing (X.presheaf.stalk x) := hexcx.1.1
  have : IsDomain (X.presheaf.stalk x) := hst.1
  have : IsIntegrallyClosed (X.presheaf.stalk x) := hst.2
  have : IsNormalDomain (X.presheaf.stalk x) := ⟨hst.1, hst.2⟩
  have hle : ringKrullDim (X.presheaf.stalk x) ≤ 2 :=
    (ringKrullDim_stalk_le_topologicalKrullDim x).trans_eq hdim
  have h1 : ¬ ringKrullDim (X.presheaf.stalk x) ≤ 1 := fun h =>
    hx (isRegularLocalRing_of_normal_isDomain_dim_le_one _ hst.2 h)
  exact hasResolutionByNormalizedBlowUps_of_isExcellent_of_ringKrullDim_eq_two _ hexcx
    (eq_two_of_le_two_of_not_le_one _ hle h1)

end KLOS.HodgeRes

end
