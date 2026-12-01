module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PhaseSeparatedDual
public import LeanEval.DirichletWeyl.WeylBoundDraft.EnvelopedDualIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinWeightedL1

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhaseMellinBound
open Complex Real MeasureTheory Set ProductMellin
open scoped ContDiff

/-- Quantitative estimate of the actual four-dimensional phase-weighted Mellin integral.
The scalar envelope retains its full tails and the profile enters through its actual weighted L1 norm. -/
theorem exists_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (r ε : ℝ) (hr : 1/2 < r) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (w : (ZMod q)ˣ)
      (G : Space 4 → ℂ) (a b : Fin 4 → ℝ), ContDiff ℝ ∞ G →
      (∀ i, 0 < a i) → Function.support G ⊆ box a b →
      ∀ (η : ℝ → ℂ) (l z : ℝ), ContDiff ℝ ∞ η → 0 < l → Function.support η ⊆ Icc l z →
      (∀ x ∈ Function.support G, η (CubicPhaseMellin.ratio x) = 1) →
      ∀ (P : ℝ) (σ : Fin 4 → ℝ), (∀ i, r ≤ σ i) → ∀ B M R : ℝ,
      0 ≤ B → 0 ≤ M → 1 ≤ R →
      Integrable (fun u : Space 4 => (1+‖u‖)^2*‖verticalSpectrum G σ u‖) →
      (∫ u : Space 4, (1+‖u‖)^2*‖verticalSpectrum G σ u‖) ≤ B →
      (∀ t, ‖OneDimensionalMellin.spectrum (CubicPhaseMellin.phaseProfile η P) (-t)‖ ≤
        (M/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4) →
      ‖∫ v : Space 4, verticalSpectrum (fun x => CubicPhaseMellin.phase P x*G x) σ v*
        SignedHDual.nonprincipal χ w (verticalLine σ v)‖ ≤
          C*M*B*(q : ℝ)^(3/2+ε)*R^(1/2+ε) := by
  obtain ⟨D,hD,hdual⟩ := EnvelopedDualIntegral.exists_bound hA hprime r ε hr hε hε1
  refine ⟨(2*π)⁻¹*D,by positivity,?_⟩
  intro q _ hq χ hχ w G a b hG ha hs η l z hη hl hηs hηone P σ hσ B M R hB hM hR hi hBnd hg
  have hgm := ((OneDimensionalMellin.integrable_spectrum (CubicPhaseMellin.contDiff_phaseProfile hη P)
    hl ((CubicPhaseMellin.support_phaseProfile η P).trans hηs)).comp_neg).aestronglyMeasurable
  obtain ⟨_,hb⟩ := hdual q hq χ hχ w σ hσ (verticalSpectrum G σ)
    (fun t => OneDimensionalMellin.spectrum (CubicPhaseMellin.phaseProfile η P) (-t))
    (integrable_verticalSpectrum hG ha hs σ).aestronglyMeasurable hgm B M R hB hM hR hi hBnd hg
  rw [PhaseSeparatedDual.nonprincipal_phase_identity hq χ hχ w hG ha hs hη hl hηs hηone P σ
    (fun i => hr.trans_le (hσ i)),norm_mul,norm_inv]
  have hc : ‖(2*π : ℂ)‖ = 2*π := by
    rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [hc]
  calc
    _ ≤ (2*π)⁻¹*(D*M*B*(q : ℝ)^(3/2+ε)*R^(1/2+ε)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

/-- Seven genuine spatial derivatives in dimension four suffice; the constant is uniform
in the profile, conductor, phase size, and real parts within the fixed compact set. -/
theorem exists_spatial_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (r ε : ℝ) (hr : 1/2 < r) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (a b : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) {K : Set (Fin 4 → ℝ)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (w : (ZMod q)ˣ)
      (G : Space 4 → ℂ), ContDiff ℝ ∞ G → Function.support G ⊆ box a b →
      ∀ (η : ℝ → ℂ) (l z : ℝ), ContDiff ℝ ∞ η → 0 < l → Function.support η ⊆ Icc l z →
      (∀ x ∈ Function.support G, η (CubicPhaseMellin.ratio x) = 1) →
      ∀ (P : ℝ) (σ : Fin 4 → ℝ), σ ∈ K → (∀ i, r ≤ σ i) → ∀ B M R : ℝ,
      0 ≤ B → 0 ≤ M → 1 ≤ R →
      (∀ j ≤ 7, ∀ x ∈ box a b, ‖iteratedFDeriv ℝ j G x‖ ≤ B) →
      (∀ t, ‖OneDimensionalMellin.spectrum (CubicPhaseMellin.phaseProfile η P) (-t)‖ ≤
        (M/(1+|t|)^(1/2 : ℝ))/(1+|t|/R)^4) →
      ‖∫ v : Space 4, verticalSpectrum (fun x => CubicPhaseMellin.phase P x*G x) σ v*
        SignedHDual.nonprincipal χ w (verticalLine σ v)‖ ≤
          C*M*B*(q : ℝ)^(3/2+ε)*R^(1/2+ε) := by
  obtain ⟨D,hD,hdual⟩ := exists_bound hA hprime r ε hr hε hε1
  obtain ⟨J,hJ,hsp⟩ := MellinWeightedL1.exists_spatial_bound a b ha hK 2
  refine ⟨D*J,mul_pos hD hJ,?_⟩
  intro q _ hq χ hχ w G hG hs η l z hη hl hηs hηone P σ hσK hσ B M R hB hM hR hb hg
  obtain ⟨hi,hint⟩ := hsp G hG hs B hB hb σ hσK
  have h := hdual q hq χ hχ w G a b hG ha hs η l z hη hl hηs hηone P σ hσ
    (J*B) M R (by positivity) hM hR hi hint hg
  convert h using 1; ring

end DirichletWeylBound.PhaseMellinBound
