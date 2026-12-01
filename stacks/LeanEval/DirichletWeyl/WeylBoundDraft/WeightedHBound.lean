module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HSeriesMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellinShift
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalResidueAmbient
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalResidueBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinDualBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedHBound
open Complex Real MeasureTheory Set ProductMellin PrincipalResidueBound
open scoped ContDiff

/-- The genuine arithmetic H sum with any smooth compact positive-orthant profile keeps all sixteen principal strata. -/
theorem sum_eq_residues {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (w : (ZMod q)ˣ)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1/2) (τ : Fin 4 → ℝ) (hτ : ∀ i, 1/2 < τ i) :
    (∑' v : GlobalHSeries.Index, HSeriesMellin.weightedTerm χ w f v) =
      ((2*π:ℝ)^4:ℂ)⁻¹*(residueSum χ f c +
        ∫ t : Space 4, verticalSpectrum f τ t*SignedHDual.nonprincipal χ w (verticalLine τ t)) := by
  let σ : Fin 4 → ℝ := fun _ => 1+c
  have hσ : ∀ i, 1 < σ i := fun _ => by dsimp [σ]; linarith
  have hσhalf : ∀ i, 1/2 < σ i := fun i => by linarith [hσ i]
  have hn := ProductMellinShift.integrable_integrand hq χ hχ w hf ha hs σ hσhalf
  change Integrable (fun t : Space 4 => verticalSpectrum f σ t*SignedHDual.nonprincipal χ w (verticalLine σ t)) at hn
  have ht := HSeriesMellin.integrable_principal_nonprincipal χ w hf ha hs σ hσ
  have hp : Integrable (fun t : Space 4 => verticalSpectrum f σ t*DualAllPrimes.principal χ (verticalLine σ t)) := by
    convert ht.sub hn using 1
    funext t
    simp only [Pi.sub_apply,mul_add,add_sub_cancel_right]
  rw [HSeriesMellin.weighted_sum_eq_principal_nonprincipal χ w hf ha hs σ hσ]
  simp_rw [mul_add]
  rw [integral_add hp hn, ProductMellinShift.nonprincipal_integral_eq hq χ hχ w hf ha hs σ τ hσhalf hτ]
  rw [PrincipalResidueAmbient.principal_full_expansion hq χ hχ hf ha hs hc hc1]
  unfold residueSum
  ring

/-- A full weighted arithmetic sum is controlled by separate genuine principal and nonprincipal Mellin norms. -/
theorem exists_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (r c ε : ℝ) (hr : 1/2 < r) (hc : 0 < c) (hc1 : c < 1/2) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ w : (ZMod q)ˣ,
      ∀ (f : Space 4 → ℂ) (a b : Fin 4 → ℝ), ContDiff ℝ ∞ f →
      (∀ i, 0 < a i) → Function.support f ⊆ box a b →
      ∀ Bp Bn : ℝ, 0 ≤ Bp → 0 ≤ Bn → MellinBound f c Bp →
      ∀ τ : Fin 4 → ℝ, (∀ i, r ≤ τ i) →
      (∀ t : Space 4, (1+‖t‖)^10*‖verticalSpectrum f τ t‖ ≤ Bn) →
      ‖∑' v : GlobalHSeries.Index, HSeriesMellin.weightedTerm χ w f v‖ ≤
        K*(Bp*(q:ℝ)^(c+ε)+Bn*(q:ℝ)^(3/2+ε)) := by
  obtain ⟨D,hD,hprincipal⟩ := PrincipalResidueBound.exists_residueSum_bound c ε hc hc1 hε
  obtain ⟨E,hE,hdual⟩ := MellinDualBound.exists_mellin_bound hA hprime r ε hr hε hε1
  let P : ℂ := ((2*π:ℝ)^4:ℂ)⁻¹
  refine ⟨(‖P‖+1)*(D+E),by positivity,?_⟩
  intro q _ hq χ hχ w f a b hf ha hs Bp Bn hBp hBn hp τ hτ hn
  have hpb := hprincipal q hq χ hχ f a b hf ha hs Bp hBp hp
  have hnb := hdual q hq χ hχ w f a b hf ha hs τ hτ Bn hBn hn
  rw [sum_eq_residues hq χ hχ w hf ha hs hc hc1 τ (fun i => hr.trans_le (hτ i)), norm_mul]
  calc
    _ ≤ ‖P‖*(‖residueSum χ f c‖+
        ‖∫ t : Space 4, verticalSpectrum f τ t*SignedHDual.nonprincipal χ w (verticalLine τ t)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ ≤ ‖P‖*(D*Bp*(q:ℝ)^(c+ε)+E*Bn*(q:ℝ)^(3/2+ε)) := by gcongr
    _ ≤ (‖P‖+1)*((D+E)*Bp*(q:ℝ)^(c+ε)+(D+E)*Bn*(q:ℝ)^(3/2+ε)) := by
      gcongr <;> linarith
    _ = _ := by ring

end DirichletWeylBound.WeightedHBound
