module

public import LeanEval.DirichletWeyl.WeylBoundDraft.JointModulusFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.JointModulusMellin
open Complex MeasureTheory Set Filter JointModulusFourier
open scoped Topology ContDiff FourierTransform

/-- The cubic phase retains the real complementary modulus coordinate. -/
def cubicPhase (q : ℕ) (η : ℝ) (x : FourSpace) : ℂ :=
  Complex.exp ((2*Real.pi*η*x 0*x 1*x 2/((q : ℝ)*x 3) : ℝ) * Complex.I)

theorem isOpen_positive : IsOpen (ProductMellin.positive (d := 4)) := by
  have he : ProductMellin.positive (d := 4) = ⋂ i : Fin 4, {x : FourSpace | 0 < x i} := by
    ext x
    simp only [ProductMellin.positive, mem_ofPred_eq, mem_iInter]
  rw [he]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const
    (ProductMellin.contDiff_coordinate i).continuous)

theorem contDiffOn_cubicPhase {q : ℕ} [NeZero q] (η : ℝ) :
    ContDiffOn ℝ ∞ (cubicPhase q η) (ProductMellin.positive (d := 4)) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  apply Complex.contDiff_exp.comp_contDiffOn
  apply ContDiffOn.mul _ contDiffOn_const
  apply Complex.ofRealCLM.contDiff.comp_contDiffOn
  exact (((contDiffOn_const.mul (ProductMellin.contDiff_coordinate 0).contDiffOn).mul
    (ProductMellin.contDiff_coordinate 1).contDiffOn).mul
    (ProductMellin.contDiff_coordinate 2).contDiffOn).div
    (contDiffOn_const.mul (ProductMellin.contDiff_coordinate 3).contDiffOn)
    (fun x hx => (mul_pos hq (hx 3)).ne')

/-- Compact cutoff turns positive-orthant smoothness into global smoothness without extending the kernel. -/
theorem contDiff_cutoff_mul {ψ : FourSpace → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {a b : Fin 4 → ℝ} (ha : ∀ i, 0 < a i)
    (hψs : Function.support ψ ⊆ ProductMellin.box a b)
    {f : FourSpace → ℂ} (hf : ContDiffOn ℝ ∞ f (ProductMellin.positive (d := 4))) :
    ContDiff ℝ ∞ (fun x => (ψ x : ℂ)*f x) := by
  have hts : tsupport ψ ⊆ ProductMellin.box a b :=
    closure_minimal hψs (ProductMellin.isCompact_box a b).isClosed
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport ψ
  · have hp : x ∈ ProductMellin.positive := fun i => (ha i).trans_le (hts hx i).1
    exact (Complex.ofRealCLM.contDiff.comp hψ).contDiffAt.mul
      (hf.contDiffAt (isOpen_positive.mem_nhds hp))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [hy,Complex.ofReal_zero,zero_mul,Pi.zero_apply]

def plusWeight {q : ℕ} (χ : DirichletCharacter ℂ q) (T d : ℝ) (n : DyadicSeries.Scale)
    (ε : Fin 3 → ℝ) (η : ℝ) (ψ : FourSpace → ℝ) (x : FourSpace) : ℂ :=
  (ψ x : ℂ) * (cubicPhase q η x * fourPlus χ T d n ε x)

def minusWeight {q : ℕ} (χ : DirichletCharacter ℂ q) (T d : ℝ) (n : DyadicSeries.Scale)
    (ε : Fin 3 → ℝ) (η : ℝ) (ψ : FourSpace → ℝ) (x : FourSpace) : ℂ :=
  (ψ x : ℂ) * (cubicPhase q η x * fourMinus χ T d n ε x)

theorem contDiff_plusWeight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale)
    (ε : Fin 3 → ℝ) (η : ℝ) {ψ : FourSpace → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {a b : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) (hψs : Function.support ψ ⊆ ProductMellin.box a b) :
    ContDiff ℝ ∞ (plusWeight χ T d n ε η ψ) := by
  unfold plusWeight
  exact contDiff_cutoff_mul hψ ha hψs ((contDiffOn_cubicPhase η).mul (contDiffOn_fourPlus χ hT hd n ε))

theorem contDiff_minusWeight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale)
    (ε : Fin 3 → ℝ) (η : ℝ) {ψ : FourSpace → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {a b : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) (hψs : Function.support ψ ⊆ ProductMellin.box a b) :
    ContDiff ℝ ∞ (minusWeight χ T d n ε η ψ) := by
  unfold minusWeight
  exact contDiff_cutoff_mul hψ ha hψs ((contDiffOn_cubicPhase η).mul (contDiffOn_fourMinus χ hT hd n ε))

theorem support_plusWeight {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (ε : Fin 3 → ℝ) (η : ℝ) (ψ : FourSpace → ℝ) :
    Function.support (plusWeight χ T d n ε η ψ) ⊆ Function.support ψ := by
  intro x hx h0
  exact hx (by simp only [plusWeight,h0,Complex.ofReal_zero,zero_mul])

theorem support_minusWeight {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (ε : Fin 3 → ℝ) (η : ℝ) (ψ : FourSpace → ℝ) :
    Function.support (minusWeight χ T d n ε η ψ) ⊆ Function.support ψ := by
  intro x hx h0
  exact hx (by simp only [minusWeight,h0,Complex.ofReal_zero,zero_mul])

/-- Actual four-variable plus Fourier/phase weight has the absolutely convergent Mellin inversion. -/
theorem inversion_plusWeight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale)
    (ε : Fin 3 → ℝ) (η : ℝ) {ψ : FourSpace → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {a b : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) (hψs : Function.support ψ ⊆ ProductMellin.box a b)
    (σ : Fin 4 → ℝ) {x : FourSpace} (hx : x ∈ ProductMellin.positive) :
    Integrable (ProductMellin.verticalSpectrum (plusWeight χ T d n ε η ψ) σ) ∧
    plusWeight χ T d n ε η ψ x = ((2*Real.pi : ℝ)^4 : ℂ)⁻¹ * ∫ t : FourSpace,
      ProductMellin.verticalSpectrum (plusWeight χ T d n ε η ψ) σ t *
        ∏ i, (x i : ℂ)^(-ProductMellin.verticalLine σ t i) := by
  have hf := contDiff_plusWeight χ hT hd n ε η hψ ha hψs
  have hs := (support_plusWeight χ T d n ε η ψ).trans hψs
  exact ⟨ProductMellin.integrable_verticalSpectrum hf ha hs σ,
    ProductMellin.inversion_separated hf ha hs σ hx⟩

theorem inversion_minusWeight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (n : DyadicSeries.Scale)
    (ε : Fin 3 → ℝ) (η : ℝ) {ψ : FourSpace → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {a b : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) (hψs : Function.support ψ ⊆ ProductMellin.box a b)
    (σ : Fin 4 → ℝ) {x : FourSpace} (hx : x ∈ ProductMellin.positive) :
    Integrable (ProductMellin.verticalSpectrum (minusWeight χ T d n ε η ψ) σ) ∧
    minusWeight χ T d n ε η ψ x = ((2*Real.pi : ℝ)^4 : ℂ)⁻¹ * ∫ t : FourSpace,
      ProductMellin.verticalSpectrum (minusWeight χ T d n ε η ψ) σ t *
        ∏ i, (x i : ℂ)^(-ProductMellin.verticalLine σ t i) := by
  have hf := contDiff_minusWeight χ hT hd n ε η hψ ha hψs
  have hs := (support_minusWeight χ T d n ε η ψ).trans hψs
  exact ⟨ProductMellin.integrable_verticalSpectrum hf ha hs σ,
    ProductMellin.inversion_separated hf ha hs σ hx⟩

end DirichletWeylBound.JointModulusMellin
