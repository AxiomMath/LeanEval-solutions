module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalResidueAmbient
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualProductMellinShift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualPrincipalResidues
open Complex Real MeasureTheory ProductMellin HOctantPoisson PrincipalResidueStrata
open scoped ContDiff
variable {q : ℕ} [NeZero q]

/-- Every true residue stratum of the actual plus Mellin weight is absolutely integrable. -/
theorem integrable_plus_stratum (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1/2) (S U : Finset (Fin 4)) :
    Integrable (integrand χ (HActualMellin.plusWeight χ T d k e ψ) S (PrincipalResidueExpansion.sides c U)) := by
  exact PrincipalResidueExpansion.integrable_sides hq χ hχ
    (JointModulusMellin.contDiff_plusWeight χ hT hd k _ _ hψ ha hs) ha
    ((JointModulusMellin.support_plusWeight χ T d k _ _ ψ).trans hs) hc hc' S U

/-- The actual sampled plus H sum equals all sixteen principal residue strata plus its shifted nonprincipal integral. -/
theorem plus_sum_eq_residues (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    (τ : Fin 4 → ℝ) (hτ : ∀ i, 1/2 < τ i) :
    (∑' v : GlobalHSeries.Index, HActualMellin.sampledPlus χ T d k e ψ v) =
      ((2*π:ℝ)^4:ℂ)⁻¹ *
      ((∑ S : Finset (Fin 4), (2*π : ℂ)^S.card *
        PrincipalResidueStrata.integral χ (HActualMellin.plusWeight χ T d k e ψ) S (fun _ => 1-c)) +
      (∫ t : Space 4, verticalSpectrum (HActualMellin.plusWeight χ T d k e ψ) τ t *
        SignedHDual.nonprincipal χ ((signProduct q e)) (verticalLine τ t))) := by
  rw [ActualProductMellinShift.plus_sum_eq_mixed_lines hq χ hχ hT hd k e hψ ha hs
    (fun _ => 1+c) τ (fun _ => by linarith) hτ]
  rw [PrincipalResidueAmbient.principal_full_expansion (f := HActualMellin.plusWeight χ T d k e ψ) hq χ hχ
    (JointModulusMellin.contDiff_plusWeight χ hT hd k _ _ hψ ha hs) ha
    ((JointModulusMellin.support_plusWeight χ T d k _ _ ψ).trans hs) hc hc']

/-- Every true residue stratum of the actual minus Mellin weight is absolutely integrable. -/
theorem integrable_minus_stratum (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1/2) (S U : Finset (Fin 4)) :
    Integrable (integrand χ (HActualMellin.minusWeight χ T d k e ψ) S (PrincipalResidueExpansion.sides c U)) := by
  exact PrincipalResidueExpansion.integrable_sides hq χ hχ
    (JointModulusMellin.contDiff_minusWeight χ hT hd k _ _ hψ ha hs) ha
    ((JointModulusMellin.support_minusWeight χ T d k _ _ ψ).trans hs) hc hc' S U

/-- The actual sampled minus H sum equals all sixteen principal residue strata plus its shifted nonprincipal integral. -/
theorem minus_sum_eq_residues (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    (τ : Fin 4 → ℝ) (hτ : ∀ i, 1/2 < τ i) :
    (∑' v : GlobalHSeries.Index, HActualMellin.sampledMinus χ T d k e ψ v) =
      ((2*π:ℝ)^4:ℂ)⁻¹ *
      ((∑ S : Finset (Fin 4), (2*π : ℂ)^S.card *
        PrincipalResidueStrata.integral χ (HActualMellin.minusWeight χ T d k e ψ) S (fun _ => 1-c)) +
      (∫ t : Space 4, verticalSpectrum (HActualMellin.minusWeight χ T d k e ψ) τ t *
        SignedHDual.nonprincipal χ (-(signProduct q e)) (verticalLine τ t))) := by
  rw [ActualProductMellinShift.minus_sum_eq_mixed_lines hq χ hχ hT hd k e hψ ha hs
    (fun _ => 1+c) τ (fun _ => by linarith) hτ]
  rw [PrincipalResidueAmbient.principal_full_expansion (f := HActualMellin.minusWeight χ T d k e ψ) hq χ hχ
    (JointModulusMellin.contDiff_minusWeight χ hT hd k _ _ hψ ha hs) ha
    ((JointModulusMellin.support_minusWeight χ T d k _ _ ψ).trans hs) hc hc']

end DirichletWeylBound.ActualPrincipalResidues
