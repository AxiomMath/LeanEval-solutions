module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCellCode
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCellSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspMellinSeries
open Complex MeasureTheory AllCuspLogPackets AllCuspDoubleCosets AllCuspDoubleCosetKernel
open AllCuspCellCode AllCuspPositiveLift
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma modulus_le_lowerLeft (i j : SingularCusp χ) (d : Classes χ i j) :
    (modulus χ i j d:ℝ) ≤ |lowerLeft χ i j d| := by
  rw [lowerLeft_abs]
  have hi : 1 ≤ Real.sqrt (CuspWidthArithmetic.width q (RationalCuspAtlas.matrix i.val):ℝ) := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast CuspWidthArithmetic.width_pos q (RationalCuspAtlas.matrix i.val)
  have hj : 1 ≤ Real.sqrt (CuspWidthArithmetic.width q (RationalCuspAtlas.matrix j.val):ℝ) := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast CuspWidthArithmetic.width_pos q (RationalCuspAtlas.matrix j.val)
  calc
    _ = 1*(modulus χ i j d:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hj hi) (by positivity)

/-- Absolute convergence of the actual geometric c-series on the sharp half-plane. -/
lemma summable_real_weight (i j : SingularCusp χ) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun d : Classes χ i j => |lowerLeft χ i j d|^(-(2*σ))) := by
  have h := (CuspCellSeries.summable_weight (width χ j) (width χ i) hσ).comp_injective (code_injective χ i j)
  change Summable (fun d : Classes χ i j => (modulus χ i j d:ℝ)^(-(2*σ))) at h
  apply h.of_nonneg_of_le (fun d=>Real.rpow_nonneg (abs_nonneg _) _)
  intro d
  exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (modulus χ i j d).property)
    (modulus_le_lowerLeft χ i j d) (by linarith)

/-- Genuine two-cusp Dirichlet-series coefficient, with the character fixed by the compact Gram. -/
def coefficient (i j : SingularCusp χ) (s : ℂ) (d : Classes χ i j) : ℂ :=
  EffectiveNebentypus.character χ (representative χ i j d).val *
    ((|lowerLeft χ i j d|:ℝ):ℂ)^(-(2*s))

lemma norm_coefficient (i j : SingularCusp χ) (s : ℂ) (d : Classes χ i j) :
    ‖coefficient χ i j s d‖=|lowerLeft χ i j d|^(-(2*s.re)) := by
  rw [coefficient,norm_mul,EffectiveNebentypus.norm_character,one_mul,
    norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr (lowerLeft_nonzero χ i j d))]
  congr 1
  simp

lemma summable_norm_coefficient (i j : SingularCusp χ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun d : Classes χ i j => ‖coefficient χ i j s d‖) := by
  simpa only [norm_coefficient] using summable_real_weight χ i j hs

lemma summable_coefficient (i j : SingularCusp χ) {s : ℂ} (hs : 1 < s.re) :
    Summable (coefficient χ i j s) := (summable_norm_coefficient χ i j hs).of_norm

/-- The genuine finite cusp-index scattering matrix, initially defined by its convergent geometric series. -/
def scattering (i j : SingularCusp χ) (s : ℂ) : ℂ :=
  (Real.sqrt Real.pi:ℂ)*Gamma (s-1/2)/Gamma s * ∑' d : Classes χ i j, coefficient χ i j s d

/-- The gamma factor is exactly the absolutely integrable horizontal power kernel. -/
theorem scattering_eq_integral_series (i j : SingularCusp χ) {s : ℂ} (hs : 1 < s.re) :
    scattering χ i j s=(∫ u : ℝ, EisensteinKernel.unitKernel s u)*
      ∑' d : Classes χ i j, coefficient χ i j s d := by
  rw [scattering,EisensteinKernel.integral_unitKernel (by linarith)]

end DirichletWeylBound.AllCuspMellinSeries
