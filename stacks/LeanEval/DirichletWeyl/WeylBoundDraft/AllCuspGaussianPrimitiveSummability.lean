module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspSchwartzPrimitiveWave
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPrimitiveContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspGaussianPrimitiveSummability
open AllCuspCellCode
open Classical Complex AllCuspLogPackets
open scoped ComplexConjugate

lemma amplitude_bound {f : ℝ→ℂ} {C : ℝ} (hf : ∀ u,‖f u‖≤C*Real.exp (3*u/2))
    {y : ℝ} (hy : 0<y) : ‖(Real.exp (Real.log y/2):ℂ)*f (Real.log y)‖≤C*y^2 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (Real.log y/2)*(C*Real.exp (3*Real.log y/2)) :=
      mul_le_mul_of_nonneg_left (hf _) (Real.exp_pos _).le
    _ = C*y^2 := by
      rw [mul_left_comm,←Real.exp_add,
        show Real.log y/2+3*Real.log y/2=Real.log y+Real.log y by ring,
        Real.exp_add,Real.exp_log hy]
      ring

/-- An actual Gaussian-type exponential log bound gives the summability required by the original
Schwartz-to-primitive wave identification, through the genuine primitive exponent-two series. -/
lemma summable_term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (j : SingularCusp χ) (g : SchwartzMap ℝ ℂ) {C : ℝ} (hC : 0≤C)
    (hg : ∀ u,‖g u‖≤C*Real.exp (3*u/2)) (z : UpperHalfPlane) :
    Summable (fun n : BinaryLatticeGCD.Primitive=>‖AllCuspSchwartzPrimitiveWave.term χ j g z n‖) := by
  let A : (Fin 2→Fin q)→ℂ := fun a=>
    conj (AllCuspFiniteRowKernel.rowKernel χ j j ((a 1).val:ZMod q) ((a 0).val:ZMod q))
  let w : ℝ := width χ j
  let Z := (RationalCuspAtlas.matrix j.val)⁻¹ • z
  have hw : 0<w := by dsimp [w];exact_mod_cast (width χ j).pos
  have hs := (BinaryPrimitiveContinuation.summable_height q A Z (s:=2) (by norm_num)).norm
  apply (hs.mul_left (C/w^2)).of_nonneg_of_le (fun n=>norm_nonneg _)
  intro n
  let y : ℝ := (BinaryPrimitiveMatrices.representative n • Z).im
  have hy : 0<y := (BinaryPrimitiveMatrices.representative n • Z).im_pos
  have ha := amplitude_bound hg (div_pos hy hw)
  have he : A (MultidimensionalPoisson.residues 2 q n.val)=
      conj (AllCuspFiniteRowKernel.rowKernel χ j j (n.val 1:ZMod q) (n.val 0:ZMod q)) := by
    simp only [A,BinaryThetaInversion.residue_cast]
  change ‖AllCuspSchwartzPrimitiveWave.term χ j g z n‖≤
    C/w^2*‖A (MultidimensionalPoisson.residues 2 q n.val)*(y:ℂ)^(2:ℂ)‖
  rw [he,Complex.cpow_two,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]
  unfold AllCuspSchwartzPrimitiveWave.term AllCuspSchwartzPrimitiveWave.logHeight
  change ‖conj (AllCuspFiniteRowKernel.rowKernel χ j j (n.val 1:ZMod q) (n.val 0:ZMod q))*
    (Real.exp (Real.log (y/w)/2):ℂ)*g (Real.log (y/w))‖≤_
  rw [mul_assoc,norm_mul]
  exact (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans_eq (by field_simp)

end DirichletWeylBound.AllCuspGaussianPrimitiveSummability
