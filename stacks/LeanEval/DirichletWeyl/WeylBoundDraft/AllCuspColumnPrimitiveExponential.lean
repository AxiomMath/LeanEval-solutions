module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspNormalizedContinuation
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspSchwartzPrimitiveWave

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspColumnPrimitiveExponential
open Classical Complex AllCuspLogPackets AllCuspCellCode
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def coefficient (j : SingularCusp χ) (n : BinaryLatticeGCD.Primitive) : ℂ :=
  conj (AllCuspFiniteRowKernel.rowKernel χ j j (n.val 1:ZMod q) (n.val 0:ZMod q))

def term (j : SingularCusp χ) (z : UpperHalfPlane) (s : ℂ) (n : BinaryLatticeGCD.Primitive) : ℂ :=
  coefficient χ j n*Complex.exp (s*AllCuspSchwartzPrimitiveWave.logHeight χ j z n)

lemma scaled_height {w y : ℝ} (hw : 0<w) (hy : 0<y) (s : ℂ) :
    (w:ℂ)^(-s)*(y:ℂ)^s=Complex.exp (s*(Real.log (y/w):ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hw.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ←Complex.ofReal_log hw.le,←Complex.ofReal_log hy.le,←Complex.exp_add,
    Real.log_div hy.ne' hw.ne',Complex.ofReal_sub]
  congr 1
  ring

lemma term_eq (j : SingularCusp χ) (z : UpperHalfPlane) (s : ℂ) (n : BinaryLatticeGCD.Primitive) :
    term χ j z s n=(width χ j:ℂ)^(-s)*(coefficient χ j n*
      ((BinaryPrimitiveMatrices.representative n • ((RationalCuspAtlas.matrix j.val)⁻¹ • z)).im:ℂ)^s) := by
  rw [mul_left_comm]
  have h := scaled_height (w:=(width χ j:ℝ)) (by exact_mod_cast (width χ j).pos)
    (BinaryPrimitiveMatrices.representative n • ((RationalCuspAtlas.matrix j.val)⁻¹ • z)).im_pos s
  simp only [Complex.ofReal_natCast] at h
  rw [h]
  rfl

/-- Literal signed normalized column series, written in the original logarithmic heights. -/
lemma column_eq (j : SingularCusp χ) (z : UpperHalfPlane) {s : ℂ} (hs : 1<s.re) :
    AllCuspNormalizedContinuation.column χ j z s=
      (width χ j:ℂ)/(2*(q:ℂ))*∑'n : BinaryLatticeGCD.Primitive,term χ j z s n := by
  rw [AllCuspNormalizedContinuation.column_eq_primitive χ j j z hs,
    AllCuspPrimitiveCharacter.correctedRow_series]
  simp only [term_eq,tsum_mul_left,AllCuspNormalizedContinuation.factor,coefficient]
  ring

lemma summable_norm (j : SingularCusp χ) (z : UpperHalfPlane) {s : ℂ} (hs : 1<s.re) :
    Summable (fun n : BinaryLatticeGCD.Primitive=>‖term χ j z s n‖) := by
  let A : (Fin 2→Fin q)→ℂ := fun a=>conj
    (AllCuspFiniteRowKernel.rowKernel χ j j ((a 1).val:ZMod q) ((a 0).val:ZMod q))
  have ht := (BinaryPrimitiveContinuation.summable_height q A
    ((RationalCuspAtlas.matrix j.val)⁻¹ • z) hs).mul_left ((width χ j:ℂ)^(-s))
  apply ht.norm.congr
  intro n
  simp only [term_eq,norm_mul,A,coefficient,BinaryThetaInversion.residue_cast]

lemma norm_term (j : SingularCusp χ) (z : UpperHalfPlane) (σ t : ℝ) (n : BinaryLatticeGCD.Primitive) :
    ‖term χ j z ((σ:ℂ)+(t:ℂ)*Complex.I) n‖=‖term χ j z (σ:ℂ) n‖ := by
  simp [term,norm_mul,Complex.norm_exp]

end DirichletWeylBound.AllCuspColumnPrimitiveExponential
