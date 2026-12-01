module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfPointBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddZRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundedThetaJetWeights

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaHalfZRegularity
open UpperHalfPlane Complex Set TernaryThetaCoordinates TernaryThetaPartialDerivatives
open TernaryThetaRectangularDiscriminant TernaryThetaRectangularVectorKernel
open TernaryThetaCosetZRegularity TernaryThetaNegativeJets TernaryThetaSelectedDilation
open scoped ContDiff

/-- Actual physical lattice point of the half-source kernel in the original source coordinate. -/
def physicalPoint (M R : ℕ) (r : Residues M R) (w : Fin 3 → ℤ) : Fin 3 → ℝ :=
  dilateVector (point M R r w)

lemma weighted_scalar_bounds (M R : ℕ) [NeZero M] [NeZero R] (r : Residues M R) (τ : ℍ) (n : ℕ)
    {K : Set (ℝ×ℝ)} (hK : IsCompact K) :
    ∃ b : (Fin 3→ℤ)→ℝ, Summable b ∧ ∀w p,p∈K →
      (1+‖physicalPoint M R r w‖)*‖iteratedFDeriv ℝ n (fun z => scalarTerm (logPoint z) τ.re τ.im (physicalPoint M R r w)) p‖≤b w := by
  obtain ⟨a,C,ha,hC,h⟩ := TernaryThetaZGaussian.compact_bound hK τ.im_pos le_rfl n
  refine ⟨(fun w => C*((1+‖physicalPoint M R r w‖)^(2*n+1)*Real.exp (-a*‖physicalPoint M R r w‖^2))),
    (TernaryThetaHalfPointBounds.summable_polynomial M R r ha (2*n+1)).mul_left C,?_⟩
  intro w p hp
  have hb := (norm_iterated_scalarTerm n p τ.re τ.im (physicalPoint M R r w)).trans
    (h p hp τ.im ⟨le_rfl,le_rfl⟩ (physicalPoint M R r w))
  calc
    _ ≤ (1+‖physicalPoint M R r w‖)*(C*(1+‖physicalPoint M R r w‖)^(2*n)*Real.exp (-a*‖physicalPoint M R r w‖^2)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by rw [pow_succ];ring_nf

lemma product_smooth (u v : ℝ) (w : Fin 3→ℝ) :
    ContDiff ℝ ∞ (fun p => logNegative p w*scalarTerm (logPoint p) u v w) :=
  (logNegative_contDiff w).mul (contDiff_scalarTerm u v w)

lemma product_bounds (M R : ℕ) [NeZero M] [NeZero R] (r : Residues M R) (τ : ℍ) (n : ℕ) :
    CompactSmoothSeries.HasCompactBounds (fun w => iteratedFDeriv ℝ n
      (fun p => logNegative p (physicalPoint M R r w)*scalarTerm (logPoint p) τ.re τ.im (physicalPoint M R r w))) := by
  intro K hK
  obtain ⟨B,hB,hN⟩ := compact_jet_bound hK n
  choose b hb h using fun j => weighted_scalar_bounds M R r τ j hK
  refine ⟨(fun w => ∑i∈Finset.range (n+1),(n.choose i:ℝ)*B*b (n-i) w),?_,?_⟩
  · exact summable_sum (fun i _ => (hb (n-i)).mul_left _)
  intro w p hp
  apply (norm_iteratedFDeriv_mul_le (logNegative_contDiff (physicalPoint M R r w))
    (contDiff_scalarTerm τ.re τ.im (physicalPoint M R r w)) p (by simp)).trans
  apply Finset.sum_le_sum
  intro i hi
  have hneg := (hN p hp i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (physicalPoint M R r w)).trans
    (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (physicalPoint M R r w)] : ‖physicalPoint M R r w‖≤1+‖physicalPoint M R r w‖) hB.le)
  calc
    _ ≤ (n.choose i:ℝ)*(B*(1+‖physicalPoint M R r w‖))*
        ‖iteratedFDeriv ℝ (n-i) (fun z => scalarTerm (logPoint z) τ.re τ.im (physicalPoint M R r w)) p‖ := by gcongr
    _ = (n.choose i:ℝ)*B*((1+‖physicalPoint M R r w‖)*
        ‖iteratedFDeriv ℝ (n-i) (fun z => scalarTerm (logPoint z) τ.re τ.im (physicalPoint M R r w)) p‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h (n-i) w p hp) (by positivity)

lemma scalar_bounds (M R : ℕ) [NeZero M] [NeZero R] (r : Residues M R) (τ : ℍ) (n : ℕ) :
    CompactSmoothSeries.HasCompactBounds (fun w => iteratedFDeriv ℝ n
      (fun p => scalarTerm (logPoint p) τ.re τ.im (physicalPoint M R r w))) := by
  intro K hK
  obtain ⟨b,hb,h⟩ := weighted_scalar_bounds M R r τ n hK
  refine ⟨b,hb,fun w p hp => ?_⟩
  exact (le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg (physicalPoint M R r w)])).trans (h w p hp)

/-- The actual normalized summand in the original source logarithmic chart. -/
def logTerm (odd : Bool) (M R : ℕ) (r : Residues M R) (τ : ℍ)
    (w : Fin 3 → ℤ) (p : ℝ × ℝ) : ℂ :=
  if odd then ((τ.im^(3/2:ℝ) : ℝ) : ℂ) *
    (logNegative p (physicalPoint M R r w) * scalarTerm (logPoint p) τ.re τ.im (physicalPoint M R r w))
  else (Real.sqrt τ.im : ℂ) * scalarTerm (logPoint p) τ.re τ.im (physicalPoint M R r w)

lemma logTerm_smooth (odd : Bool) (M R : ℕ) (r : Residues M R) (τ : ℍ) (w : Fin 3 → ℤ) :
    ContDiff ℝ ∞ (logTerm odd M R r τ w) := by
  cases odd
  · exact contDiff_const.mul (contDiff_scalarTerm τ.re τ.im (physicalPoint M R r w))
  · exact contDiff_const.mul (product_smooth τ.re τ.im (physicalPoint M R r w))

lemma logTerm_bounds (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R]
    (r : Residues M R) (τ : ℍ) (n : ℕ) :
    CompactSmoothSeries.HasCompactBounds (fun w => iteratedFDeriv ℝ n (logTerm odd M R r τ w)) := by
  cases odd
  · exact BoundedThetaJetWeights.compact_derivatives (fun _ => (Real.sqrt τ.im : ℂ))
      ‖(Real.sqrt τ.im : ℂ)‖ (norm_nonneg _) (fun _ => le_rfl) _
      (fun w => contDiff_scalarTerm τ.re τ.im (physicalPoint M R r w)) n (scalar_bounds M R r τ n)
  · exact BoundedThetaJetWeights.compact_derivatives (fun _ => ((τ.im^(3/2:ℝ) : ℝ) : ℂ))
      ‖((τ.im^(3/2:ℝ) : ℝ) : ℂ)‖ (norm_nonneg _) (fun _ => le_rfl) _
      (fun w => product_smooth τ.re τ.im (physicalPoint M R r w)) n (product_bounds M R r τ n)

end DirichletWeylBound.TernaryThetaHalfZRegularity
