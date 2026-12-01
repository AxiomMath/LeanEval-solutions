module

public import LeanEval.DirichletWeyl.WeylBoundDraft.JointModulusMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledPlusFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinScaling

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.RescaledFourierProfile
open Complex Real MeasureTheory Set Filter CoupledPoissonWeight
open scoped ContDiff Topology FourierTransform

abbrev FourSpace := ProductMellin.Space 4

def physicalScales (q : ℕ) (M : Fin 3 → ℝ) (C : ℝ) : Fin 4 → ℝ :=
  Fin.lastCases (C/q) M

def point (L : Fin 4 → ℝ) (z : FourSpace) : FourSpace := WithLp.toLp 2 (fun i => L i*z i)

def frequency (ε μ : Fin 3 → ℝ) (z : FourSpace) : Space :=
  WithLp.toLp 2 (fun i => ε i*μ i*z i.castSucc/z 3)

def frequencyScale (n : DyadicSeries.Scale) (M : Fin 3 → ℝ) (C : ℝ) (i : Fin 3) : ℝ :=
  DyadicPoisson.scales n i*M i/C

def barePlus {q : ℕ} (χ : DirichletCharacter ℂ q) (T d : ℝ) (n : DyadicSeries.Scale)
    (ε : Fin 3 → ℝ) (L : Fin 4 → ℝ) (Ψ : FourSpace → ℂ) (z : FourSpace) : ℂ :=
  Ψ z*JointModulusFourier.fourPlus χ T d n ε (point L z)

def unitPlus {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ)
    (ε μ : Fin 3 → ℝ) (Ψ : FourSpace → ℂ) (z : FourSpace) : ℂ :=
  Ψ z*𝓕 (RescaledPlusJets.unitKernel χ T Y₁ Y₂ (X/z 3)) (frequency ε μ z)

lemma physicalScales_pos {q : ℕ} [NeZero q] {M : Fin 3 → ℝ} (hM : ∀ i, 0 < M i)
    {C : ℝ} (hC : 0 < C) (i : Fin 4) : 0 < physicalScales q M C i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact div_pos hC (Nat.cast_pos.mpr (NeZero.pos q))
  · simpa [physicalScales] using hM j

lemma frequency_rescale {q : ℕ} [NeZero q] (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ)
    (C : ℝ) (z : FourSpace) :
    DyadicRescale.scale n (JointModulusFourier.signedFrequency q ε (point (physicalScales q M C) z)) =
      frequency ε (frequencyScale n M C) z := by
  ext i
  simp only [DyadicRescale.scale_apply,JointModulusFourier.signedFrequency,point,
    physicalScales,Fin.lastCases_castSucc,frequency,frequencyScale]
  change DyadicPoisson.scales n i*(ε i*(M i*z i.castSucc)/((q:ℝ)*(C/q*z 3))) = _
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hmod : (q:ℝ)*(C/q*z 3) = C*z 3 := by field_simp
  rw [hmod]
  simp only [div_mul_eq_div_div]
  ring

lemma fourPlus_rescale {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (C : ℝ) (z : FourSpace) :
    JointModulusFourier.fourPlus χ T d n ε (point (physicalScales q M C) z) =
      ((Real.sqrt (NormalizedMinusEstimate.volumeScale n) : ℂ)/(2*I))*
        𝓕 (RescaledPlusJets.unitKernel χ T (DyadicRescale.firstScale q n) (DyadicRescale.secondScale q d n)
          (NormalizedMinusEstimate.argumentScale n C/z 3)) (frequency ε (frequencyScale n M C) z) := by
  rw [JointModulusFourier.fourPlus,RescaledPlusFourier.fourier_normalized_plus,frequency_rescale]
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hmod : (q:ℝ)*(C/q*z 3) = C*z 3 := by field_simp
  have he : NormalizedMinusEstimate.argumentScale n ((q:ℝ)*(point (physicalScales q M C) z) 3) =
      NormalizedMinusEstimate.argumentScale n C/z 3 := by
    change Real.sqrt (NormalizedMinusEstimate.volumeScale n)/((q:ℝ)*(C/q*z 3)) = _
    rw [hmod,NormalizedMinusEstimate.argumentScale,div_mul_eq_div_div]
  rw [he]

/-- Exact bare-profile rescaling retains the original positive transform factor 1/(2I). -/
theorem barePlus_eq_unitPlus {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (C : ℝ) (Ψ : FourSpace → ℂ) :
    barePlus χ T d n ε (physicalScales q M C) Ψ = fun z =>
      ((Real.sqrt (NormalizedMinusEstimate.volumeScale n) : ℂ)/(2*I))*
        unitPlus χ T (DyadicRescale.firstScale q n) (DyadicRescale.secondScale q d n)
          (NormalizedMinusEstimate.argumentScale n C) ε (frequencyScale n M C) Ψ z := by
  funext z
  rw [barePlus,fourPlus_rescale,unitPlus]
  ring

lemma support_barePlus {q : ℕ} (χ : DirichletCharacter ℂ q) (T d : ℝ) (n : DyadicSeries.Scale)
    (ε : Fin 3 → ℝ) (L : Fin 4 → ℝ) (Ψ : FourSpace → ℂ) :
    Function.support (barePlus χ T d n ε L Ψ) ⊆ Function.support Ψ := by
  intro z hz he
  exact hz (show barePlus χ T d n ε L Ψ z = 0 by rw [barePlus,he,zero_mul])

lemma point_scalePoint (L : Fin 4 → ℝ) (hL : ∀ i, L i ≠ 0) (x : FourSpace) :
    point L (MellinScaling.scalePoint L x) = x := by
  ext i
  change L i*(x i/L i)=x i
  field_simp [hL i]

/-- The physical bare weight is exactly the dilation of the normalized profile. -/
theorem dilate_barePlus {q : ℕ} (χ : DirichletCharacter ℂ q) (T d : ℝ) (n : DyadicSeries.Scale)
    (ε : Fin 3 → ℝ) (L : Fin 4 → ℝ) (hL : ∀ i, L i ≠ 0) (Ψ : FourSpace → ℂ) :
    MellinScaling.dilate L (barePlus χ T d n ε L Ψ) = fun x =>
      MellinScaling.dilate L Ψ x*JointModulusFourier.fourPlus χ T d n ε x := by
  funext x
  rw [MellinScaling.dilate,barePlus,point_scalePoint L hL]
  rfl

lemma contDiff_point (L : Fin 4 → ℝ) : ContDiff ℝ ∞ (point L) :=
  PiLp.contDiff_toLp.comp (contDiff_pi.mpr (fun i => contDiff_const.mul (ProductMellin.contDiff_coordinate i)))

/-- A smooth complex cutoff on any fixed positive box gives a genuinely smooth normalized bare profile. -/
theorem contDiff_barePlus {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale) (ε : Fin 3 → ℝ)
    (L : Fin 4 → ℝ) (hL : ∀ i, 0 < L i) {Ψ : FourSpace → ℂ} (hΨ : ContDiff ℝ ∞ Ψ)
    {a b : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) (hs : Function.support Ψ ⊆ ProductMellin.box a b) :
    ContDiff ℝ ∞ (barePlus χ T d n ε L Ψ) := by
  have hf : ContDiffOn ℝ ∞ (fun z => JointModulusFourier.fourPlus χ T d n ε (point L z))
      (ProductMellin.positive (d := 4)) :=
    (JointModulusFourier.contDiffOn_fourPlus χ hT hd n ε).comp (contDiff_point L).contDiffOn
      (fun z hz i => mul_pos (hL i) (hz i))
  have hts : tsupport Ψ ⊆ ProductMellin.box a b := closure_minimal hs (ProductMellin.isCompact_box a b).isClosed
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport Ψ
  · have hp : z ∈ ProductMellin.positive := fun i => (ha i).trans_le (hts hz i).1
    exact hΨ.contDiffAt.mul (hf.contDiffAt (JointModulusMellin.isOpen_positive.mem_nhds hp))
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
    simp only [barePlus,hy,zero_mul,Pi.zero_apply]

end DirichletWeylBound.RescaledFourierProfile
