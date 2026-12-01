module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalShift
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicProfileError
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalResidueAmbient
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalResidueBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicPrincipalProfile
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin
open scoped ContDiff

/-- The unestimated actual spectral remainder is retained as a named contribution. -/
def error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (R : Space → ℂ) (σ : Fin 4 → ℝ) : ℂ :=
  ((2*π:ℝ)^4:ℂ)⁻¹*∫t : Space,R t*DualAllPrimes.principal χ (verticalLine σ t)

/-- An actual profile spectrum may have a remainder; the exact consumer keeps it, and derives
its integrability from the true profile and anisotropic main term. -/
theorem profile_eq_principal_add_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (P : Space → ℂ) (R : Space → ℂ) (L : Fin 4 → ℝ) (F : Amplitude) (σ : Fin 4 → ℝ) (V U : ℝ)
    (hrep : ∀t,verticalSpectrum P σ t=AnisotropicShear.spectrum (kernel q L F σ) V U t+R t)
    (hP : Integrable (fun t : Space => verticalSpectrum P σ t*DualAllPrimes.principal χ (verticalLine σ t)))
    (hi : Integrable (fun p : Space×ℝ => kernel q L F σ p.1 p.2*
      DualAllPrimes.principal χ (shift σ p.1 p.2)) (AnisotropicHExchange.measure U)) :
    ((2*π:ℝ)^4:ℂ)⁻¹*(∫t : Space,verticalSpectrum P σ t*
      DualAllPrimes.principal χ (verticalLine σ t))=
        AnisotropicPrincipal.principal χ L F σ V U+error χ R σ := by
  have hs (t : Space) (y : ℝ) : verticalLine σ (PhaseIntegralShear.translate t y)=shift σ t y :=
    (PhaseSeparatedDual.shift_verticalLine σ t y).symm
  have hK := AnisotropicShear.integrable_spectrum (kernel q L F σ)
    (fun t => DualAllPrimes.principal χ (verticalLine σ t)) V U (by simpa only [hs] using hi)
  have hR : Integrable (fun t : Space => R t*DualAllPrimes.principal χ (verticalLine σ t)) := by
    convert hP.sub hK using 1
    funext t
    simp only [Pi.sub_apply]
    rw [hrep]
    ring
  have he := AnisotropicShear.integral_spectrum (kernel q L F σ)
    (fun t => DualAllPrimes.principal χ (verticalLine σ t)) V U (by simpa only [hs] using hi)
  simp_rw [hs] at he
  simp_rw [hrep,add_mul]
  rw [integral_add hK hR,he,error,AnisotropicPrincipal.principal]
  ring

lemma integrable_compact {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {P : Space → ℂ} {a b : Fin 4 → ℝ} (hP : ContDiff ℝ ∞ P)
    (ha : ∀i,0<a i) (hs : Function.support P⊆box a b)
    (σ : Fin 4 → ℝ) (hσ : ∀i,1<σ i) :
    Integrable (fun t : Space=>verticalSpectrum P σ t*DualAllPrimes.principal χ (verticalLine σ t)) := by
  have hn := ProductMellinShift.integrable_integrand hq χ hχ (1 : (ZMod q)ˣ) hP ha hs σ
    (fun i=>by linarith [hσ i])
  have ht := HSeriesMellin.integrable_principal_nonprincipal χ (1 : (ZMod q)ˣ) hP ha hs σ hσ
  convert ht.sub hn using 1
  funext t
  simp only [Pi.sub_apply,ProductMellinShift.integrand,mul_add,add_sub_cancel_right]

/-- Every one of the sixteen actual residue strata is included in the exact principal
anisotropic representation; the actual spectral approximation error is kept explicitly. -/
theorem residue_eq_principal_add_error {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {P : Space → ℂ} {a b : Fin 4 → ℝ} (hP : ContDiff ℝ ∞ P)
    (ha : ∀i,0<a i) (hs : Function.support P⊆box a b)
    {c : ℝ} (hc : 0<c) (hc2 : c<1/2) (R : Space → ℂ)
    (L : Fin 4 → ℝ) (F : Amplitude) (V U : ℝ)
    (hrep : ∀t,verticalSpectrum P (fun _=>1+c) t=
      AnisotropicShear.spectrum (kernel q L F (fun _=>1+c)) V U t+R t)
    (hi : Integrable (fun p : Space×ℝ=>kernel q L F (fun _=>1+c) p.1 p.2*
      DualAllPrimes.principal χ (shift (fun _=>1+c) p.1 p.2)) (AnisotropicHExchange.measure U)) :
    ((2*π:ℝ)^4:ℂ)⁻¹*PrincipalResidueBound.residueSum χ P c=
      AnisotropicPrincipal.principal χ L F (fun _=>1+c) V U+error χ R (fun _=>1+c) := by
  unfold PrincipalResidueBound.residueSum
  rw [←PrincipalResidueAmbient.principal_full_expansion hq χ hχ hP ha hs hc hc2]
  exact profile_eq_principal_add_error χ P R L F (fun _=>1+c) V U hrep
    (integrable_compact hq χ hχ hP ha hs _ (fun _=>by linarith)) hi

/-- All sixteen strata equal the left-line principal contribution plus both actual errors:
the spectral approximation error and the explicit finite-contour/concentration error. -/
theorem residue_eq_shifted_add_errors {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {P : Space → ℂ} {a b : Fin 4 → ℝ} (hP : ContDiff ℝ ∞ P)
    (ha : ∀i,0<a i) (hs : Function.support P⊆box a b)
    {c : ℝ} (hc : 0<c) (hc2 : c<1/2) (R : Space → ℂ)
    (L : Fin 4 → ℝ) (F : Amplitude) (r V U : ℝ) (hr : 0≤r)
    (hrep : ∀t,verticalSpectrum P (fun _=>1+c) t=
      AnisotropicShear.spectrum (kernel q L F (fun _=>1+c)) V U t+R t)
    (hF : ∀y∈Icc (-U) U,r < |y| → ∀s : Fin 4 → ℂ,
      (∀i,s i∈AnisotropicContourRectangle.rectangle (1-c) (1+c) r) → ∀j,
      DifferentiableAt ℂ (fun w=>F (Function.update s j w) y) (s j))
    (hi : ∀k : ℕ,k≤4 → Integrable (fun p : Space×ℝ=>AnisotropicPrincipalCoordinate.integrand
      χ L F p.2 (AnisotropicPrincipalProduct.line (1-c) (1+c) k) p.1) (AnisotropicHExchange.measure U)) :
    ((2*π:ℝ)^4:ℂ)⁻¹*PrincipalResidueBound.residueSum χ P c=
      AnisotropicPrincipal.principal χ L F (fun _=>1-c) V U+
      AnisotropicPrincipalShift.remainder χ L F (1-c) (1+c) r V U+error χ R (fun _=>1+c) := by
  have hia : Integrable (fun p : Space×ℝ=>kernel q L F (fun _=>1+c) p.1 p.2*
      DualAllPrimes.principal χ (shift (fun _=>1+c) p.1 p.2)) (AnisotropicHExchange.measure U) := by
    simpa only [AnisotropicPrincipalProduct.line_zero,AnisotropicPrincipalCoordinate.integrand] using hi 0 (by norm_num)
  rw [residue_eq_principal_add_error hq χ hχ hP ha hs hc hc2 R L F V U hrep hia]
  rw [(AnisotropicPrincipalShift.principal_eq_shift_add_remainder hq χ hχ L F
    (by linarith) (by linarith) hr V U hF hi).2]

end DirichletWeylBound.AnisotropicPrincipalProfile
