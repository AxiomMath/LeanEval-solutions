module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledFourierProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicFourierRescale
public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledSmallMinusJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.RescaledMinusFourierProfile
open Complex Real MeasureTheory Set Filter CoupledPoissonWeight RescaledFourierProfile
open scoped ContDiff Topology FourierTransform

def bareMinus {q : ℕ} (χ : DirichletCharacter ℂ q) (T d : ℝ) (n : DyadicSeries.Scale)
    (ε : Fin 3 → ℝ) (L : Fin 4 → ℝ) (Ψ : FourSpace → ℂ) (z : FourSpace) : ℂ :=
  Ψ z*JointModulusFourier.fourMinus χ T d n ε (point L z)

def unitMinus {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ)
    (ε μ : Fin 3 → ℝ) (Ψ : FourSpace → ℂ) (z : FourSpace) : ℂ :=
  Ψ z*𝓕 (RescaledMinusJets.unitKernel χ T Y₁ Y₂ (X/z 3)) (frequency ε μ z)

lemma fourMinus_rescale {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (C : ℝ) (z : FourSpace) :
    JointModulusFourier.fourMinus χ T d n ε (point (physicalScales q M C) z) =
      (Real.sqrt (NormalizedMinusEstimate.volumeScale n) : ℂ)*
        𝓕 (RescaledMinusJets.unitKernel χ T (DyadicRescale.firstScale q n) (DyadicRescale.secondScale q d n)
          (NormalizedMinusEstimate.argumentScale n C/z 3)) (frequency ε (frequencyScale n M C) z) := by
  rw [JointModulusFourier.fourMinus,DyadicFourierRescale.fourier_normalized_minus,frequency_rescale]
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hmod : (q:ℝ)*(C/q*z 3) = C*z 3 := by field_simp
  have he : NormalizedMinusEstimate.argumentScale n ((q:ℝ)*(point (physicalScales q M C) z) 3) =
      NormalizedMinusEstimate.argumentScale n C/z 3 := by
    change Real.sqrt (NormalizedMinusEstimate.volumeScale n)/((q:ℝ)*(C/q*z 3)) = _
    rw [hmod,NormalizedMinusEstimate.argumentScale,div_mul_eq_div_div]
  rw [he]
  rfl

/-- Exact bare-profile rescaling has the original square-root-volume factor. -/
theorem bareMinus_eq_unitMinus {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (C : ℝ) (Ψ : FourSpace → ℂ) :
    bareMinus χ T d n ε (physicalScales q M C) Ψ = fun z =>
      (Real.sqrt (NormalizedMinusEstimate.volumeScale n) : ℂ)*
        unitMinus χ T (DyadicRescale.firstScale q n) (DyadicRescale.secondScale q d n)
          (NormalizedMinusEstimate.argumentScale n C) ε (frequencyScale n M C) Ψ z := by
  funext z
  rw [bareMinus,fourMinus_rescale,unitMinus]
  ring

lemma support_bareMinus {q : ℕ} (χ : DirichletCharacter ℂ q) (T d : ℝ) (n : DyadicSeries.Scale)
    (ε : Fin 3 → ℝ) (L : Fin 4 → ℝ) (Ψ : FourSpace → ℂ) :
    Function.support (bareMinus χ T d n ε L Ψ) ⊆ Function.support Ψ := by
  intro z hz he
  exact hz (show bareMinus χ T d n ε L Ψ z = 0 by rw [bareMinus,he,zero_mul])

/-- The physical bare weight is exactly the dilation of the normalized profile. -/
theorem dilate_bareMinus {q : ℕ} (χ : DirichletCharacter ℂ q) (T d : ℝ) (n : DyadicSeries.Scale)
    (ε : Fin 3 → ℝ) (L : Fin 4 → ℝ) (hL : ∀ i, L i ≠ 0) (Ψ : FourSpace → ℂ) :
    MellinScaling.dilate L (bareMinus χ T d n ε L Ψ) = fun x =>
      MellinScaling.dilate L Ψ x*JointModulusFourier.fourMinus χ T d n ε x := by
  funext x
  rw [MellinScaling.dilate,bareMinus,point_scalePoint L hL]
  rfl

/-- A smooth complex cutoff on any fixed positive box gives a genuinely smooth normalized bare profile. -/
theorem contDiff_bareMinus {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale) (ε : Fin 3 → ℝ)
    (L : Fin 4 → ℝ) (hL : ∀ i, 0 < L i) {Ψ : FourSpace → ℂ} (hΨ : ContDiff ℝ ∞ Ψ)
    {a b : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) (hs : Function.support Ψ ⊆ ProductMellin.box a b) :
    ContDiff ℝ ∞ (bareMinus χ T d n ε L Ψ) := by
  have hf : ContDiffOn ℝ ∞ (fun z => JointModulusFourier.fourMinus χ T d n ε (point L z))
      (ProductMellin.positive (d := 4)) :=
    (JointModulusFourier.contDiffOn_fourMinus χ hT hd n ε).comp (contDiff_point L).contDiffOn
      (fun z hz i => mul_pos (hL i) (hz i))
  have hts : tsupport Ψ ⊆ ProductMellin.box a b := closure_minimal hs (ProductMellin.isCompact_box a b).isClosed
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport Ψ
  · have hp : z ∈ ProductMellin.positive := fun i => (ha i).trans_le (hts hz i).1
    exact hΨ.contDiffAt.mul (hf.contDiffAt (JointModulusMellin.isOpen_positive.mem_nhds hp))
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
    simp only [bareMinus,hy,zero_mul,Pi.zero_apply]

end DirichletWeylBound.RescaledMinusFourierProfile
