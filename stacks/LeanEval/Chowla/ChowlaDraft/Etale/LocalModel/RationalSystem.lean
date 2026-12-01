module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.Etale.AffineInstances
public import LeanEval.Chowla.ChowlaDraft.Etale.AffineCompactification
public import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticCover
public import LeanEval.Chowla.ChowlaDraft.Etale.PadicComplexEmbedding
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicTraceFormulaFinal

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The `ℚ_ℓ`-cohomology of the `𝔽_q`-model of a Kummer sheaf

For `G₀ ≠ 0` in `𝔽_q[x₁,…,x_n]`, `ringChar 𝔽_q ≠ 2`, we fix once and for all
(`kummerSite`, `kummerPoint`, ...) a big étale site containing `U = Spec 𝔽_q[x][1/G₀]`, a geometric
point, and the compactification `principalOpenCompactification`; `kummerCohomology` is
`H^i_c(U_{k̄}, L_{G₀} ⊗ ℚ_ℓ)` with its geometric Frobenius `kummerFrobenius`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial Stacks.EtaleCohomology

universe u

namespace ChowlaDraft
namespace LocalModel
namespace RationalSystem

attribute [local instance] HasDerivedCategory.standard

variable {Fq : Type u} [Field Fq] [Fintype Fq] {n : ℕ} (G₀ : MvPolynomial (Fin n) Fq)

/-- The big étale site containing `U_{G₀}`. -/
def site : BigEtaleSite.{u} := BigEtaleSite.containing (Spec (.of (PrincipalOpenRing Fq n G₀)))

lemma contains : (site G₀).Contains (Spec (.of (PrincipalOpenRing Fq n G₀))) :=
  BigEtaleSite.contains_containing _

variable (hF : ringChar Fq ≠ 2)
  [ConnectedSpace (Spec (.of (PrincipalOpenRing Fq n G₀)))]

include hF in
lemma isUnit_two : IsUnit (2 : PrincipalOpenRing Fq n G₀) :=
  QuadraticCover.isUnit_two_of_ringChar hF

lemma isUnit_G : IsUnit (algebraMap (MvPolynomial (Fin n) Fq) (PrincipalOpenRing Fq n G₀) G₀) :=
  IsLocalization.Away.algebraMap_isUnit _

/-- A geometric point of `U_{G₀}`. -/
def point : GeometricPoint (Spec (.of (PrincipalOpenRing Fq n G₀))) :=
  Stacks.Frobenius.geometricPointAt _ (Classical.choice (ConnectedSpace.toNonempty (α := Spec (.of (PrincipalOpenRing Fq n G₀)))))

variable (ℓ : ℕ) [Fact ℓ.Prime] (kbar : Type u) [Field kbar] [Algebra Fq kbar]

/-- The `ℓ`-adic Kummer character of `U_{G₀}`. -/
def character :
    EtaleFundamentalGroup (Spec (.of (PrincipalOpenRing Fq n G₀))) (point G₀) →*
      GL (Fin 1) ℚ_[ℓ] :=
  QuadraticCover.quadraticCoverCharacter (isUnit_two G₀ hF) (isUnit_G G₀) (point G₀) ℓ

lemma continuous_character : Continuous (character G₀ hF ℓ) := by
  exact QuadraticCover.continuous_quadraticCoverCharacter (isUnit_two G₀ hF) (isUnit_G G₀)
    (point G₀) ℓ

/-- `H^i_c(U_{G₀,k̄}, L_{G₀} ⊗ ℚ_ℓ)`. -/
def cohomology (i : ℤ) : ModuleCat.{u + 1} ℚ_[ℓ] :=
  haveI : IsNoetherian (Spec (.of (PrincipalOpenRing Fq n G₀))) := inferInstance
  LAdicSheaf.rationalGeometricCompactlySupportedCohomology (site G₀) ((site G₀).obj _ (contains G₀))
    ℓ (specStructureMap Fq (PrincipalOpenRing Fq n G₀)) (principalOpenCompactification Fq n G₀) kbar
    (LAdicSheaf.representationSheaf (site G₀) ((site G₀).obj _ (contains G₀)) (point G₀)
      (character G₀ hF ℓ) (continuous_character G₀ hF ℓ)) i

variable [IsAlgClosure Fq kbar] (p q : ℕ) [Fact p.Prime] [CharP Fq p]
  (hcard : Fintype.card Fq = p ^ q)

/-- The geometric Frobenius on `H^i_c(U_{G₀,k̄}, L_{G₀} ⊗ ℚ_ℓ)`. -/
def frobenius (i : ℤ) : cohomology G₀ hF ℓ kbar i ⟶ cohomology G₀ hF ℓ kbar i :=
  haveI : IsNoetherian (Spec (.of (PrincipalOpenRing Fq n G₀))) := inferInstance
  haveI : IsAlgClosed kbar := IsAlgClosure.isAlgClosed Fq
  haveI : CharP kbar p := charP_of_injective_algebraMap (algebraMap Fq kbar).injective p
  LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (site G₀) ((site G₀).obj _ (contains G₀))
    ℓ (specStructureMap Fq (PrincipalOpenRing Fq n G₀)) (principalOpenCompactification Fq n G₀) kbar
    p q hcard
    (LAdicSheaf.representationSheaf (site G₀) ((site G₀).obj _ (contains G₀)) (point G₀)
      (character G₀ hF ℓ) (continuous_character G₀ hF ℓ)) i

end RationalSystem
end LocalModel
end ChowlaDraft
