module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedShortAFEOffDiagonalTails
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroOutside

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedShortAFEZeroNormalization
open Complex WeightedShortAFERawTerms AdmissibleShortHFullFamily
open scoped ComplexConjugate

/-- The original spectral normalization of the actual selected zero family. -/
def selectedSign (T Δ : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (M : ℕ) : ℂ :=
  factor b*conj (AdmissibleShortZeroFamily.family χ b T Δ (AdmissibleShortZeroOutside.selected q T M)
    (FrequencyLatticeTail.box (frequencyCutoff q T M:ℝ)))

/-- The original spectral normalization of the entire actual complementary zero family. -/
def outsideSign (T Δ : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (M : ℕ) : ℂ :=
  factor b*conj (AdmissibleShortZeroFamily.outside χ b T Δ M (AdmissibleShortZeroOutside.selected q T M))

/-- Every original zero pattern lies in exactly the actual selected family or its full complement. -/
lemma decomposition (T Δ : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (M : ℕ) :
    WeightedShortAFEOffDiagonalTails.zeroPart T Δ χ b M=selectedSign T Δ χ b M+outsideSign T Δ χ b M := by
  rw [WeightedShortAFEOffDiagonalTails.zeroPart,
    AdmissibleShortZeroFamily.actual_decomposition χ b T Δ M (AdmissibleShortZeroOutside.selected q T M)
      (fun v _=>AdmissibleShortZeroOutside.selected_subset q T M v)]
  simp only [map_add,mul_add,selectedSign,outsideSign]

/-- Exact PLUS1/pi and MINUS2/pi constants survive norm and conjugation. -/
lemma norm_factor (b : Bool) : ‖factor b‖=(if b then 2 else 1)/Real.pi := by
  cases b <;> simp [factor,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]

lemma norm_zeroPart (T Δ : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (M : ℕ) :
    ‖WeightedShortAFEOffDiagonalTails.zeroPart T Δ χ b M‖=
      ((if b then 2 else 1)/Real.pi)*‖zeroResidual χ b T Δ M‖ := by
  rw [WeightedShortAFEOffDiagonalTails.zeroPart,norm_mul,norm_conj,norm_factor]

lemma sum_norm_zeroPart (T Δ : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (M : ℕ) :
    (∑b : Bool,‖WeightedShortAFEOffDiagonalTails.zeroPart T Δ χ b M‖)=
      (1/Real.pi)*‖zeroResidual χ false T Δ M‖+(2/Real.pi)*‖zeroResidual χ true T Δ M‖ := by
  simp only [norm_zeroPart,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false]
  ring

/-- Both spectral signs are bounded only after their genuine normalizations are retained. -/
lemma sum_norm_le (T Δ : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (M : ℕ)
    {U : ℝ} (h : ∀b : Bool,‖zeroResidual χ b T Δ M‖≤U) :
    (∑b : Bool,‖WeightedShortAFEOffDiagonalTails.zeroPart T Δ χ b M‖)≤(3/Real.pi)*U := by
  rw [sum_norm_zeroPart]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h false) (by positivity))
    (mul_le_mul_of_nonneg_left (h true) (by positivity))).trans_eq (by ring)

end DirichletWeylBound.WeightedShortAFEZeroNormalization
