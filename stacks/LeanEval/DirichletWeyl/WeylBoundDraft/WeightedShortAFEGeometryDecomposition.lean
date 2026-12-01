module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedShortAFEDiagonalEndpoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.InfiniteWeightedShortAFEConvergence

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedShortAFEGeometryDecomposition
open Complex CubicAFEIndex OriginalWeightedShortAFETrace
variable (T Δ:ℝ) (hΔ:1≤Δ) (hT:Δ^2≤T) {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)

/-- Actual PLUS series for each arithmetic index; the modulus sum stays inside. -/
def plus (p:EisensteinAFE.CubicIndex q) : ℂ :=
  2*WeightedShortAFEGeometry.twist χ p*(∑'r:ℕ+,WeightedShortAFEGeometry.plusTerm T Δ χ p r)/(denominator p:ℂ)

/-- Actual MINUS series for each arithmetic index, retaining its original internal factor two. -/
def minus (p:EisensteinAFE.CubicIndex q) : ℂ :=
  2*WeightedShortAFEGeometry.twist χ p*(∑'r:ℕ+,WeightedShortAFEGeometry.minusTerm T Δ χ p r)/(denominator p:ℂ)

lemma identity (p:EisensteinAFE.CubicIndex q) : InfiniteWeightedShortAFEConvergence.geometry T Δ χ p=
    WeightedShortAFEDiagonalBound.term T Δ χ p+plus T Δ χ p+minus T Δ χ p := by
  unfold InfiniteWeightedShortAFEConvergence.geometry WeightedShortAFEGeometry.geometry WeightedShortAFEDiagonalBound.term plus minus
  ring

include hΔ hT in
lemma minus_pairing (p:EisensteinAFE.CubicIndex q) : minus T Δ χ p=
    (InfiniteWeightedShortAFEConvergence.coefficient p/2)*inner ℂ (leftVector T Δ hΔ hT χ p)
      (OriginalReflection.operator χ (rightVector T Δ hΔ hT χ p)) := by
  rw [WeightedShortAFEGeometry.opposite_inner T Δ hΔ hT χ p]
  unfold minus InfiniteWeightedShortAFEConvergence.coefficient
  ring

include hΔ hT in
lemma norm_minus_le (p:EisensteinAFE.CubicIndex q) : ‖minus T Δ χ p‖≤
    ‖InfiniteWeightedShortAFEConvergence.coefficient p‖*‖rightVector T Δ hΔ hT χ p‖*‖leftVector T Δ hΔ hT χ p‖ := by
  rw [minus_pairing T Δ hΔ hT χ p,norm_mul,norm_div,norm_ofNat]
  have hr : ‖OriginalReflection.operator χ (rightVector T Δ hΔ hT χ p)‖=‖rightVector T Δ hΔ hT χ p‖ :=
    (OriginalReflection.isometry χ).norm_map _
  calc
    _ ≤ (‖InfiniteWeightedShortAFEConvergence.coefficient p‖/2)*
        (‖leftVector T Δ hΔ hT χ p‖*‖rightVector T Δ hΔ hT χ p‖) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (norm_nonneg _) (by norm_num))
      simpa only [hr] using norm_inner_le_norm (leftVector T Δ hΔ hT χ p)
        (OriginalReflection.operator χ (rightVector T Δ hΔ hT χ p))
    _ ≤ _ := by
      have hn : 0≤‖InfiniteWeightedShortAFEConvergence.coefficient p‖*‖rightVector T Δ hΔ hT χ p‖*‖leftVector T Δ hΔ hT χ p‖ :=
        mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      nlinarith

include hΔ hT in
/-- Arithmetic summability of the actual MINUS row sums follows from reflection contraction. -/
lemma summable_minus : Summable (fun p:EisensteinAFE.CubicIndex q=>‖minus T Δ χ p‖) :=
  (InfiniteWeightedShortAFEConvergence.norm_criterion T Δ hΔ hT χ).of_nonneg_of_le
    (fun _=>norm_nonneg _) (norm_minus_le T Δ hΔ hT χ)

include hΔ hT in
/-- The actual NEWshort diagonal is absolutely summable throughout the admissible range. -/
lemma summable_diagonal : Summable (fun p:EisensteinAFE.CubicIndex q=>‖WeightedShortAFEDiagonalBound.term T Δ χ p‖) :=
  WeightedShortAFEDiagonalEndpoint.summable T Δ hΔ hT χ

include hΔ hT in
/-- Arithmetic summability of the PLUS row sums follows after separating the actual diagonal and MINUS. -/
lemma summable_plus : Summable (fun p:EisensteinAFE.CubicIndex q=>‖plus T Δ χ p‖) := by
  have hs := ((InfiniteWeightedShortAFEConvergence.summable_geometry T Δ hΔ hT χ).add
    (summable_diagonal T Δ hΔ hT χ)).add (summable_minus T Δ hΔ hT χ)
  apply hs.of_nonneg_of_le (fun _=>norm_nonneg _)
  intro p
  have he : plus T Δ χ p=InfiniteWeightedShortAFEConvergence.geometry T Δ χ p-
      WeightedShortAFEDiagonalBound.term T Δ χ p-minus T Δ χ p := by rw [identity T Δ χ p];ring
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)

include hΔ hT in
/-- Exact infinite arithmetic decomposition with the proved order of all sums.
This does not interchange the arithmetic and modulus indices. -/
theorem tsum_identity :
    (∑'p:EisensteinAFE.CubicIndex q,InfiniteWeightedShortAFEConvergence.geometry T Δ χ p)=
      (∑'p:EisensteinAFE.CubicIndex q,WeightedShortAFEDiagonalBound.term T Δ χ p)+
      (∑'p:EisensteinAFE.CubicIndex q,plus T Δ χ p)+(∑'p:EisensteinAFE.CubicIndex q,minus T Δ χ p) := by
  simp_rw [identity T Δ χ]
  rw [((summable_diagonal T Δ hΔ hT χ).of_norm.add (summable_plus T Δ hΔ hT χ).of_norm).tsum_add
    (summable_minus T Δ hΔ hT χ).of_norm,
    (summable_diagonal T Δ hΔ hT χ).of_norm.tsum_add (summable_plus T Δ hΔ hT χ).of_norm]

end DirichletWeylBound.WeightedShortAFEGeometryDecomposition
