module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ConstantFieldClosed
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.FunctionField
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced

set_option maxSynthPendingDepth 3

/-!
# Geometric integrality of `X` over its constant field

For `X` normal integral, proper over a field `K` of characteristic zero, the structure morphism
`X ⟶ Spec κ_X` is geometrically integral.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} {K : Type u} [Field K] (f : X ⟶ Spec (.of K))

instance [CharZero K] [IsIntegral X] [IsProper f] : CharZero (constantField f) :=
  charZero_of_injective_algebraMap (algebraMap K (constantField f)).injective

theorem separableClosure_eq_bot_of_surjective {κ F L : Type*} [Field κ] [Field F] [Field L]
    [Algebra κ F] [Algebra κ L] (φ : F →ₐ[κ] L) (hφ : Function.Surjective φ)
    (h : algebraicClosure κ F = ⊥) : separableClosure κ L = ⊥ := by
  refine bot_unique fun y hy => ?_
  obtain ⟨z, rfl⟩ := hφ y
  have h1 : IsAlgebraic κ (φ z) := (mem_separableClosure_iff.mp hy).isIntegral.isAlgebraic
  have h2 : IsAlgebraic κ z := (isAlgebraic_algHom_iff φ φ.toRingHom.injective).mp h1
  have h3 : z ∈ algebraicClosure κ F := mem_algebraicClosure_iff.mpr h2
  rw [h] at h3
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp h3
  exact Algebra.mem_bot.mpr ⟨c, (φ.commutes c).symm⟩

/-- Geometric irreducibility of `X ⟶ Spec κ_X`, from `κ_X` being algebraically closed in `K(X)`. -/
theorem geometricallyIrreducible_toSpec [IsIntegral X] [IsProper f] (hX : IsNormalScheme X) :
    GeometricallyIrreducible (constantField.toSpec f) := by
  have tf := geometricallyIrreducible_tfae_functionField (constantField f) X
    (constantField.toSpec f) (genericPoint X) (genericPoint_spec X)
  refine (tf.out 1 3).mpr ?_
  have hcl := algebraicClosure_constantField_eq_bot f hX
  have hid : (Scheme.ΓSpecIso Γ(X, ⊤)).inv ≫ X.toSpecΓ.appTop = 𝟙 _ := by
    rw [Scheme.toSpecΓ_appTop]; simp
  letI : Algebra (constantField f) (X.residueField (genericPoint X)) :=
    ((Scheme.ΓSpecIso (.of (constantField f))).inv ≫ (constantField.toSpec f).appTop ≫
      X.Γevaluation (genericPoint X)).hom.toAlgebra
  refine separableClosure_eq_bot_of_surjective
    { (X.residue (genericPoint X)).hom with commutes' := fun c => ?_ }
    (IsLocalRing.residue_surjective) hcl
  exact (congrArg (fun g => (g ≫ X.Γevaluation (genericPoint X)).hom c) hid).symm

theorem geometricallyIntegral_toSpec [CharZero K] [IsIntegral X] [IsProper f]
    (hX : IsNormalScheme X) : GeometricallyIntegral (constantField.toSpec f) := by
  have := geometricallyIrreducible_toSpec f hX
  have : PerfectField (constantField f) := PerfectField.ofCharZero
  have : GeometricallyReduced (constantField.toSpec f) := geometricallyReduced_of_isReduced _
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

end KLOS

end
