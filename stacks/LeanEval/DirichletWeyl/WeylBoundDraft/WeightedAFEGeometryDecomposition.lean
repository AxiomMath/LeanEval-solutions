module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedAFEDiagonalBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.InfiniteWeightedAFEConvergence

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedAFEGeometryDecomposition
open Complex CubicAFEIndex OriginalWeightedAFETrace
variable (T:ℝ) (hT:0<T) {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)

/-- Actual PLUS series for each arithmetic index; the modulus sum stays inside. -/
def plus (p:EisensteinAFE.CubicIndex q) : ℂ :=
  2*WeightedAFEGeometry.twist χ p*(∑'r:ℕ+,WeightedAFEGeometry.plusTerm T χ p r)/(denominator p:ℂ)

/-- Actual MINUS series for each arithmetic index, retaining its original internal factor two. -/
def minus (p:EisensteinAFE.CubicIndex q) : ℂ :=
  2*WeightedAFEGeometry.twist χ p*(∑'r:ℕ+,WeightedAFEGeometry.minusTerm T χ p r)/(denominator p:ℂ)

lemma identity (p:EisensteinAFE.CubicIndex q) : InfiniteWeightedAFEConvergence.geometry T χ p=
    WeightedAFEDiagonalBound.term T χ p+plus T χ p+minus T χ p := by
  unfold InfiniteWeightedAFEConvergence.geometry WeightedAFEGeometry.geometry WeightedAFEDiagonalBound.term plus minus
  ring

include hT in
lemma minus_pairing (p:EisensteinAFE.CubicIndex q) : minus T χ p=
    (InfiniteWeightedAFEConvergence.coefficient p/2)*inner ℂ (leftVector T hT χ p)
      (OriginalReflection.operator χ (rightVector T hT χ p)) := by
  rw [WeightedAFEGeometry.opposite_inner T hT χ p]
  unfold minus InfiniteWeightedAFEConvergence.coefficient
  ring

include hT in
lemma norm_minus_le (p:EisensteinAFE.CubicIndex q) : ‖minus T χ p‖≤
    ‖InfiniteWeightedAFEConvergence.coefficient p‖*‖rightVector T hT χ p‖*‖leftVector T hT χ p‖ := by
  rw [minus_pairing T hT χ p,norm_mul,norm_div,norm_ofNat]
  have hr : ‖OriginalReflection.operator χ (rightVector T hT χ p)‖=‖rightVector T hT χ p‖ :=
    (OriginalReflection.isometry χ).norm_map _
  calc
    _ ≤ (‖InfiniteWeightedAFEConvergence.coefficient p‖/2)*
        (‖leftVector T hT χ p‖*‖rightVector T hT χ p‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [hr] using norm_inner_le_norm (leftVector T hT χ p)
        (OriginalReflection.operator χ (rightVector T hT χ p))
    _ ≤ _ := by
      have hn : 0≤‖InfiniteWeightedAFEConvergence.coefficient p‖*‖rightVector T hT χ p‖*‖leftVector T hT χ p‖ := by positivity
      nlinarith

include hT in
/-- Arithmetic summability of the actual MINUS row sums follows from reflection contraction. -/
lemma summable_minus : Summable (fun p:EisensteinAFE.CubicIndex q=>‖minus T χ p‖) :=
  (InfiniteWeightedAFEConvergence.norm_criterion T hT χ).of_nonneg_of_le
    (fun _=>norm_nonneg _) (norm_minus_le T hT χ)

/-- The actual diagonal is absolutely summable for all T≥1. -/
lemma summable_diagonal (hT1:1≤T) : Summable (fun p:EisensteinAFE.CubicIndex q=>‖WeightedAFEDiagonalBound.term T χ p‖) := by
  obtain ⟨C,hC,hb⟩ := WeightedAFEDiagonalBound.exists_bound 1 zero_lt_one
  exact (hb q χ T hT1).1

include hT in
/-- Arithmetic summability of the PLUS row sums follows after separating the actual diagonal and MINUS. -/
lemma summable_plus (hT1:1≤T) : Summable (fun p:EisensteinAFE.CubicIndex q=>‖plus T χ p‖) := by
  have hs := ((InfiniteWeightedAFEConvergence.summable_geometry T hT χ).add
    (summable_diagonal T χ hT1)).add (summable_minus T hT χ)
  apply hs.of_nonneg_of_le (fun _=>norm_nonneg _)
  intro p
  have he : plus T χ p=InfiniteWeightedAFEConvergence.geometry T χ p-
      WeightedAFEDiagonalBound.term T χ p-minus T χ p := by rw [identity T χ p];ring
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)

include hT in
/-- Exact infinite arithmetic decomposition with the proved order of all sums.
This does not interchange the arithmetic and modulus indices. -/
theorem tsum_identity (hT1:1≤T) :
    (∑'p:EisensteinAFE.CubicIndex q,InfiniteWeightedAFEConvergence.geometry T χ p)=
      (∑'p:EisensteinAFE.CubicIndex q,WeightedAFEDiagonalBound.term T χ p)+
      (∑'p:EisensteinAFE.CubicIndex q,plus T χ p)+(∑'p:EisensteinAFE.CubicIndex q,minus T χ p) := by
  simp_rw [identity T χ]
  rw [((summable_diagonal T χ hT1).of_norm.add (summable_plus T hT χ hT1).of_norm).tsum_add
    (summable_minus T hT χ).of_norm,
    (summable_diagonal T χ hT1).of_norm.tsum_add (summable_plus T hT χ hT1).of_norm]

end DirichletWeylBound.WeightedAFEGeometryDecomposition
