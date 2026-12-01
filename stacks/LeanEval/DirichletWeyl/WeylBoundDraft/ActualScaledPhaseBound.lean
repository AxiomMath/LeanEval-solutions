module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ScaledExponentialPhaseDualBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledFourierProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualPhaseSeparatedDual

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualScaledPhaseBound
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open scoped ContDiff

/-- The genuine physical cutoff obtained from the fixed normalized box. -/
def cutoff (L : Fin 4 → ℝ) (Ψ : Space 4 → ℝ) (x : Space 4) : ℝ := Ψ (MellinScaling.scalePoint L x)

theorem contDiff_cutoff (L : Fin 4 → ℝ) {Ψ : Space 4 → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) :
    ContDiff ℝ ∞ (cutoff L Ψ) := by
  apply hΨ.comp
  unfold MellinScaling.scalePoint
  fun_prop

theorem support_cutoff (L : Fin 4 → ℝ) (hL : ∀ i, 0 < L i) {Ψ : Space 4 → ℝ}
    {a b : Fin 4 → ℝ} (hs : Function.support Ψ ⊆ box a b) :
    Function.support (cutoff L Ψ) ⊆ box (fun i => L i*a i) (fun i => L i*b i) := by
  intro x hx i
  have hi := hs hx i
  change a i ≤ x i/L i ∧ x i/L i ≤ b i at hi
  exact ⟨by simpa only [mul_comm] using (le_div_iff₀ (hL i)).mp hi.1,
    by simpa only [mul_comm] using (div_le_iff₀ (hL i)).mp hi.2⟩

/-- The original plus Poisson weight is exactly the cubic phase times the dilation
of the actual normalized Fourier profile. -/
theorem plusWeight_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (k : DyadicSeries.Scale) (e : Signs) (L : Fin 4 → ℝ) (hL : ∀ i, 0 < L i)
    (Ψ : Space 4 → ℝ) :
    HActualMellin.plusWeight χ T d k e (cutoff L Ψ) = fun x =>
      CubicPhaseMellin.phase (2*π*HActualMellin.phaseSign e/(q:ℝ)) x*
        MellinScaling.dilate L (RescaledFourierProfile.barePlus χ T d k (HActualMellin.realSigns e) L (fun z => (Ψ z : ℂ))) x := by
  rw [RescaledFourierProfile.dilate_barePlus χ T d k _ L (fun i => (hL i).ne')]
  funext x
  rw [ActualPhaseSeparatedDual.plusWeight_eq]
  rfl

/-- A bound for the actual sampled plus sum after retaining its exact principal term.
Only seven derivatives of the genuine normalized Fourier profile remain as input. -/
theorem exists_plus_residual_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (r ε : ℝ) (hr : 1/2 < r) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (a b : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i)
    {K : Set (Fin 4 → ℝ)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 0 < T → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (L : Fin 4 → ℝ), (∀ i, 0 < L i) →
      ∀ Ψ : Space 4 → ℝ, ContDiff ℝ ∞ Ψ → Function.support Ψ ⊆ box a b →
      ∀ σ τ : Fin 4 → ℝ, (∀ i, 1 < σ i) → τ ∈ K → (∀ i, r ≤ τ i) → ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ 7, ∀ z ∈ box a b,
        ‖iteratedFDeriv ℝ j (RescaledFourierProfile.barePlus χ T d k (HActualMellin.realSigns e) L (fun z => (Ψ z : ℂ))) z‖ ≤ B) →
      ‖(∑' v : GlobalHSeries.Index, HActualMellin.sampledPlus χ T d k e (cutoff L Ψ) v) -
        ((2*π:ℝ)^4:ℂ)⁻¹*(∫ t : Space 4, verticalSpectrum (HActualMellin.plusWeight χ T d k e (cutoff L Ψ)) σ t*
          DualAllPrimes.principal χ (verticalLine σ t))‖ ≤
        C*B*(∏ i, L i^(τ i))*(q:ℝ)^(3/2+ε)*
          (1+|(2*π*HActualMellin.phaseSign e/(q:ℝ))*CubicPhaseScaling.ratioScale L|)^(1/2+ε) := by
  obtain ⟨D,hD,hdual⟩ := ScaledExponentialPhaseDualBound.exists_fixed_box_bound hA hprime r ε hr hε hε1 a b ha hab hK
  let c : ℂ := ((2*π:ℝ)^4:ℂ)⁻¹
  refine ⟨(1+‖c‖)*D,by positivity,?_⟩
  intro q _ hq χ hχ T d hT hd k e L hL Ψ hΨ hs σ τ hσ hτK hτ B hB hb
  let G := RescaledFourierProfile.barePlus χ T d k (HActualMellin.realSigns e) L (fun z => (Ψ z : ℂ))
  have hΨcs : Function.support (fun z => (Ψ z : ℂ)) ⊆ box a b := by
    intro z hz
    exact hs (by simpa using hz)
  have hG : ContDiff ℝ ∞ G := RescaledFourierProfile.contDiff_barePlus χ hT hd k _ L hL
    (Complex.ofRealCLM.contDiff.comp hΨ) ha hΨcs
  have hGs : Function.support G ⊆ box a b := by
    intro z hz
    apply hs
    intro hzero
    exact hz (by simp [G,RescaledFourierProfile.barePlus,hzero])
  have hbnd := hdual q hq χ hχ (signProduct q e) L hL G hG hGs
    (2*π*HActualMellin.phaseSign e/(q:ℝ)) τ hτK hτ B hB hb
  rw [← plusWeight_eq χ T d k e L hL Ψ] at hbnd
  rw [ActualProductMellinShift.plus_sum_eq_mixed_lines hq χ hχ hT hd k e (contDiff_cutoff L hΨ)
    (fun i => mul_pos (hL i) (ha i)) (support_cutoff L hL hs) σ τ hσ (fun i => hr.trans_le (hτ i)),
    mul_add,add_sub_cancel_left,norm_mul]
  calc
    _ ≤ ‖c‖*(D*B*(∏ i, L i^(τ i))*(q:ℝ)^(3/2+ε)*
        (1+|(2*π*HActualMellin.phaseSign e/(q:ℝ))*CubicPhaseScaling.ratioScale L|)^(1/2+ε)) :=
      mul_le_mul_of_nonneg_left hbnd (norm_nonneg _)
    _ ≤ (1+‖c‖)*(D*B*(∏ i, L i^(τ i))*(q:ℝ)^(3/2+ε)*
        (1+|(2*π*HActualMellin.phaseSign e/(q:ℝ))*CubicPhaseScaling.ratioScale L|)^(1/2+ε)) := by
      apply mul_le_mul_of_nonneg_right (by linarith : ‖c‖ ≤ 1+‖c‖)
      have hprod : 0 ≤ ∏ i, L i^(τ i) := Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hL i).le _)
      positivity
    _ = _ := by ring

end DirichletWeylBound.ActualScaledPhaseBound
