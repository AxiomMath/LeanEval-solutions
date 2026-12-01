module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryCoefficientCovariance
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspProjectedAction
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspRegularizedSpan

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspGlobalCoefficient
open Classical Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup AllCuspLogPackets
open AllCuspBinaryEpstein AllCuspFiniteRowKernel AllCuspFiniteWeightAction BinaryResidueAction
open BinaryThetaModular BinaryThetaInversion BinaryLatticeAction BinaryEpsteinGCDCoefficient
open BinaryCoefficientCovariance FiniteRowCharacterProjection
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The literal projected cusp coefficient placed in the original global spatial coordinates. -/
def globalCoefficient (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) : (Fin 2→Fin q)→ℂ :=
  pullback q (RationalCuspAtlas.matrix j.val)⁻¹ (coefficient χ j j ψ)

lemma ringCoefficient_project (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (v : Fin 2→ZMod q) :
    ringCoefficient q (coefficient χ i j ψ) v=
      project ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) ψ (v 1) (v 0) := by
  change project ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) ψ ((v 1).val:ZMod q) ((v 0).val:ZMod q)=_
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

lemma ringCoefficient_global (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (v : Fin 2→ZMod q) :
    ringCoefficient q (globalCoefficient χ j ψ) v=
      ringCoefficient q (coefficient χ j j ψ) (act (reduce q (RationalCuspAtlas.matrix j.val)) v) := by
  rw [globalCoefficient,ringCoefficient_pullback,inv_inv]

lemma coefficient_even (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (v : Fin 2→ZMod q) :
    ringCoefficient q (coefficient χ i j ψ) (-v)=ringCoefficient q (coefficient χ i j ψ) v := by
  simp only [ringCoefficient_project,Pi.neg_apply]
  exact FiniteRowParity.project_even ⟨q,NeZero.pos q⟩ _ (AllCuspFiniteRowParity.row_even χ i j) ψ _ _

lemma coefficient_right (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (γ : CongruenceSubgroup.Gamma0 q) (v : Fin 2→ZMod q) :
    ringCoefficient q (coefficient χ i j ψ) (act (reduce q (cuspRight χ i γ)) v)=
      ringCoefficient q (coefficient χ i j ψ) v*KloostermanCosets.nebentypus χ γ := by
  rw [ringCoefficient_project,ringCoefficient_project,KloostermanCosets.nebentypus_apply]
  simpa only [act,FiniteTopRowAction.rowMul,Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.cons_val_fin_one,add_comm] using
    AllCuspProjectedAction.project_right χ i j ψ γ (v 1) (v 0)

lemma global_even (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (v : Fin 2→ZMod q) :
    ringCoefficient q (globalCoefficient χ j ψ) (-v)=ringCoefficient q (globalCoefficient χ j ψ) v := by
  rw [ringCoefficient_global,ringCoefficient_global,act_neg,coefficient_even]

lemma global_right (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (γ : CongruenceSubgroup.Gamma0 q) (v : Fin 2→ZMod q) :
    ringCoefficient q (globalCoefficient χ j ψ) (act (reduce q γ.val) v)=
      ringCoefficient q (globalCoefficient χ j ψ) v*KloostermanCosets.nebentypus χ γ := by
  have he : γ.val*RationalCuspAtlas.matrix j.val=RationalCuspAtlas.matrix j.val*cuspRight χ j γ := by
    unfold cuspRight
    group
  rw [ringCoefficient_global,ringCoefficient_global,act_mul,←map_mul,he,map_mul,←act_mul]
  exact coefficient_right χ j j ψ γ _

lemma transformed_even (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (v : Fin 2→ZMod q) :
    ringCoefficient q (transform q (globalCoefficient χ j ψ)) (-v)=
      ringCoefficient q (transform q (globalCoefficient χ j ψ)) v :=
  transform_even q _ (global_even χ j ψ) v

lemma transformed_right (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (γ : CongruenceSubgroup.Gamma0 q) (v : Fin 2→ZMod q) :
    ringCoefficient q (transform q (globalCoefficient χ j ψ)) (act (reduce q γ.val) v)=
      ringCoefficient q (transform q (globalCoefficient χ j ψ)) v*KloostermanCosets.nebentypus χ γ :=
  transform_eigen q _ γ.val _ (global_right χ j ψ γ) v

/-- The true completed theta continuation of the original global coefficient. -/
lemma completed_global (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (z : ℍ) (s : ℂ) :
    BinaryEpsteinContinuation.completed q (globalCoefficient χ j ψ) z s=
      AllCuspBinaryEpstein.completed χ j j ψ ((RationalCuspAtlas.matrix j.val)⁻¹ • z) s :=
  (BinaryThetaModular.completed_covariance q _ _ z s).symm

/-- Actual finite Poisson functional equation expanded in the unchanged cusp columns, with all
Gamma/q/width and genuine periodic gcd L-coefficients still explicit. -/
lemma functional_equation_span (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (z : ℍ) {s : ℂ} (hs : 1/2≤s.re) (hsHalf : s≠1/2) (hs1 : s≠1) :
    AllCuspBinaryEpstein.completed χ j j ψ ((RationalCuspAtlas.matrix j.val)⁻¹ • z) (1-s)=
      (q:ℂ)⁻¹*AllCuspRegularizedSpan.span χ (transform q (globalCoefficient χ j ψ)) z s := by
  rw [←completed_global,BinaryEpsteinFunctionalEquation.functional_equation,
    AllCuspRegularizedSpan.completed_eq_span_closed χ _ (transformed_even χ j ψ)
      (transformed_right χ j ψ) z hs hsHalf hs1]

end DirichletWeylBound.AllCuspGlobalCoefficient
