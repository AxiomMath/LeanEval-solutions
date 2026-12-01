module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ThetaSourceAffineTests
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeInverseNumerator
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeAction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ThetaPrimeSourceTests
open UpperHalfPlane OnePoint PrimeHeckeRepresentatives AffinePrimeSupport PrimeInverseNumerator
open ThetaPrimeRealScaling ThetaSourceAffineTests TernaryGaussianLattice
open TernaryThetaSchwartz TernaryThetaOddSchwartz
variable (p : ℕ) [Fact p.Prime]

lemma rational_eq (i : Index p) : PrimeHeckeAction.rational p i=PrimeNeighborIntegrality.gl p i := by
  apply Units.ext
  rfl

lemma positive : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos

lemma point_infty (z : ℍ) : PrimeHeckeAction.real p ∞ • z=point p (positive p) 0 z := by
  apply UpperHalfPlane.ext
  simpa [point] using PrimeHeckeAction.infinite_point p z

lemma point_coe (b : ZMod p) (z : ℍ) : PrimeHeckeAction.real p (b : Index p) • z=
    point (p:ℝ)⁻¹ (inv_pos.mpr (positive p)) 0 (point 1 zero_lt_one b.val z) := by
  apply UpperHalfPlane.ext
  rw [PrimeHeckeAction.finite_point]
  simp only [point,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_zero,one_mul,add_zero]
  ring

lemma dilation_infty (v : Fin 3→ℤ) :
    dilation p (real v)=(p:ℝ)⁻¹ • real (backward p v ∞) := by
  have hp := (positive p).ne'
  ext j
  fin_cases j <;> simp [dilation,real,backward,diagonalLower]
  all_goals field_simp

lemma translation_coe (b : ZMod p) (v : Fin 3→ℤ) :
    translation b.val (dilation (p:ℝ)⁻¹ (real v))=
      (p:ℝ)⁻¹ • real (backward p v (b : Index p)) := by
  have hp := (positive p).ne'
  ext j
  fin_cases j <;> simp [translation,dilation,real,backward,diagonalUpper,shear]
  all_goals field_simp

/-- Actual source pullback, with the literal inverse-conjugation numerator. -/
lemma gaussian_source (i : Index p) (z τ : ℍ) (v : Fin 3→ℤ) :
    gaussian (PrimeHeckeAction.real p i • z) τ (real v)=
      gaussian z τ ((p:ℝ)⁻¹ • real (backward p v i)) := by
  induction i using OnePoint.rec with
  | infty => rw [point_infty,gaussian_dilation,dilation_infty]
  | coe b => rw [point_coe,gaussian_dilation,gaussian_translation,translation_coe]

lemma test_source (i : Index p) (z τ : ℍ) (v : Fin 3→ℤ) :
    test (PrimeHeckeAction.real p i • z) τ (real v)=
      test z τ ((p:ℝ)⁻¹ • real (backward p v i)) := by
  induction i using OnePoint.rec with
  | infty => rw [point_infty,test_dilation,dilation_infty]
  | coe b => rw [point_coe,test_dilation,test_translation,translation_coe]

end DirichletWeylBound.ThetaPrimeSourceTests
