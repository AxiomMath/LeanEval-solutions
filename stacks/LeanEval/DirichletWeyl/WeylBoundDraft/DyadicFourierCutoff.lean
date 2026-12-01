module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualNonoscillatoryLoss
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.DyadicFourierCutoff
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open RescaledFourierProfile RescaledFourierProfileJets ActualNonoscillatoryBound
open scoped ContDiff

/-- The actual fixed product window for three positive frequencies and the modulus. -/
def window (z : FourSpace) : ℝ := ∏ i : Fin 4, DyadicPartition.window (z i)

theorem contDiff_window : ContDiff ℝ ∞ window := by
  apply contDiff_prod
  intro i _
  exact DyadicPartition.contDiff_window.comp (ProductMellin.contDiff_coordinate i)

theorem support_window : Function.support window ⊆ FourierProfileGeometry.box := by
  intro z hz i
  apply DyadicPartition.support_window
  exact (Finset.prod_ne_zero_iff.mp hz) i (Finset.mem_univ i)

theorem exists_jet_bound (N : ℕ) : ∃ J : ℝ, 0 < J ∧
    ∀ j ≤ N, ∀ z ∈ FourierProfileGeometry.box,
      ‖iteratedFDeriv ℝ j (fun z => (window z : ℂ)) z‖ ≤ J := by
  obtain ⟨J,hJ,hb⟩ := CompactJetBounds.exists_jet_bound
    (Complex.ofRealCLM.contDiff.comp contDiff_window) FourierProfileGeometry.compact_box N
  exact ⟨J,by linarith,hb⟩

/-- All cutoff choices and derivatives are now supplied by the fixed dyadic partition. -/
theorem exists_block_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (L : ℝ) (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ η K : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → T ≤ q → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → 0 < C → C ≤ (q:ℝ)^L →
      NormalizedMinusEstimate.argumentScale k C ≤ T^2*(q:ℝ)^η →
      (∀ i, frequencyScale k M C i ≤ (q:ℝ)^η) →
      ‖plusResidual χ T d k e M C window‖/((q:ℝ)*C^2) ≤ K*T^17*(q:ℝ)^ε := by
  obtain ⟨η,K,hη,hη1,hK,hb⟩ := ActualNonoscillatoryLoss.exists_bound hA hprime L hL hε
  obtain ⟨J,hJ,hj⟩ := exists_jet_bound 7
  refine ⟨η,K*J,hη,hη1,mul_pos hK hJ,?_⟩
  intro q _ hq2 hq χ hχ T d hT hTq hd k e M C hM hC hCQ hX hμ
  exact hb q hq2 hq χ hχ T d hT hTq hd k e M C hM hC hCQ hX hμ
    window contDiff_window support_window J hJ.le hj

/-- The exact inverse-square modulus factor, made globally smooth off its support. -/
def modulusWindow (z : FourSpace) : ℝ := window z*(FourierProfileGeometry.reciprocal z)^2

theorem contDiff_modulusWindow : ContDiff ℝ ∞ modulusWindow :=
  contDiff_window.mul (FourierProfileGeometry.contDiff_reciprocal.pow 2)

theorem support_modulusWindow : Function.support modulusWindow ⊆ FourierProfileGeometry.box := by
  intro z hz
  apply support_window
  exact (mul_ne_zero_iff.mp hz).1

theorem modulusWindow_eq (z : FourSpace) : modulusWindow z = window z/(z 3)^2 := by
  by_cases hz : window z = 0
  · simp [modulusWindow,hz]
  · have he := FourierProfileGeometry.denominator_eq (support_window hz)
    simp only [modulusWindow,FourierProfileGeometry.reciprocal,he,inv_pow,div_eq_mul_inv]

/-- Physical dilation of this fixed window exactly supplies 1/(q*r)^2,
including the original complementary-modulus coordinate. -/
theorem physical_modulusWindow {q : ℕ} [NeZero q] (M : Fin 3 → ℝ) {C : ℝ} (hC : C ≠ 0)
    (x : FourSpace) :
    ActualScaledPhaseBound.cutoff (physicalScales q M C) modulusWindow x/C^2 =
      ActualScaledPhaseBound.cutoff (physicalScales q M C) window x/((q:ℝ)*x 3)^2 := by
  rw [ActualScaledPhaseBound.cutoff,modulusWindow_eq]
  change window (MellinScaling.scalePoint (physicalScales q M C) x)/(x 3/(C/(q:ℝ)))^2/C^2 = _
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  by_cases hx : x 3 = 0
  · simp [hx]
  · dsimp [ActualScaledPhaseBound.cutoff]
    field_simp

/-- Genuine finite jets of the fixed inverse-square weighted dyadic window. -/
theorem exists_modulus_jet_bound (N : ℕ) : ∃ J : ℝ, 0 < J ∧
    ∀ j ≤ N, ∀ z ∈ FourierProfileGeometry.box,
      ‖iteratedFDeriv ℝ j (fun z => (modulusWindow z : ℂ)) z‖ ≤ J := by
  obtain ⟨J,hJ,hb⟩ := CompactJetBounds.exists_jet_bound
    (Complex.ofRealCLM.contDiff.comp contDiff_modulusWindow) FourierProfileGeometry.compact_box N
  exact ⟨J,by linarith,hb⟩

/-- All cutoff choices and derivatives are now supplied by the fixed dyadic partition. -/
theorem exists_modulus_block_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (L : ℝ) (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ η K : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → T ≤ q → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → 0 < C → C ≤ (q:ℝ)^L →
      NormalizedMinusEstimate.argumentScale k C ≤ T^2*(q:ℝ)^η →
      (∀ i, frequencyScale k M C i ≤ (q:ℝ)^η) →
      ‖plusResidual χ T d k e M C modulusWindow‖/((q:ℝ)*C^2) ≤ K*T^17*(q:ℝ)^ε := by
  obtain ⟨η,K,hη,hη1,hK,hb⟩ := ActualNonoscillatoryLoss.exists_bound hA hprime L hL hε
  obtain ⟨J,hJ,hj⟩ := exists_modulus_jet_bound 7
  refine ⟨η,K*J,hη,hη1,mul_pos hK hJ,?_⟩
  intro q _ hq2 hq χ hχ T d hT hTq hd k e M C hM hC hCQ hX hμ
  exact hb q hq2 hq χ hχ T d hT hTq hd k e M C hM hC hCQ hX hμ
    modulusWindow contDiff_modulusWindow support_modulusWindow J hJ.le hj

end DirichletWeylBound.DyadicFourierCutoff
