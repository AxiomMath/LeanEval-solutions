module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPhysicalProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalProfileExchange
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalProfileSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedHBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortPhysicalSpectrum
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open scoped ContDiff

variable {q : ℕ} [NeZero q]

/-- A constituent is the literal original H series of the smooth physical packet. -/
def series (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4) : ℂ :=
  ∑'z : GlobalHSeries.Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
    (AdmissibleShortPhysicalProfile.profile χ b T Δ M v e k) z

lemma summable_norm_joint (χ : DirichletCharacter ℂ q) (b : Bool) (T : ℝ)
    {Δ : ℝ} (hΔ : 0<Δ) (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs) :
    Summable (fun p : Index 4×GlobalHSeries.Index=>
      ‖HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
        (AdmissibleShortPhysicalProfile.profile χ b T Δ M v e p.1) p.2‖) :=
  PhysicalProfileExchange.summable_norm_joint χ (AdmissibleShortHProfile.twist q b e)
    (AdmissibleShortHFullFamily.smooth χ b T hΔ M v e) (AdmissibleShortHFullFamily.support χ b T Δ M v e)

lemma sum_series (χ : DirichletCharacter ℂ q) (b : Bool) (T : ℝ)
    {Δ : ℝ} (hΔ : 0<Δ) (M K : ℕ)
    (hK : ∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K)
    (v : DyadicTailSummation.Index) (e : Signs) :
    (∑k∈packets 4 K,series χ b T Δ M v e k)=
      ∑'z : GlobalHSeries.Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
        (AdmissibleShortHFullFamily.profile χ b T Δ M v e) z :=
  PhysicalProfileExchange.sum_series χ (AdmissibleShortHProfile.twist q b e)
    (AdmissibleShortHFullFamily.smooth χ b T hΔ M v e) (AdmissibleShortHFullFamily.support χ b T Δ M v e) hK

lemma tsum_series (χ : DirichletCharacter ℂ q) (b : Bool) (T : ℝ)
    {Δ : ℝ} (hΔ : 0<Δ) (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs) :
    (∑'k : Index 4,series χ b T Δ M v e k)=
      ∑'z : GlobalHSeries.Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
        (AdmissibleShortHFullFamily.profile χ b T Δ M v e) z :=
  PhysicalProfileExchange.tsum_series χ (AdmissibleShortHProfile.twist q b e)
    (AdmissibleShortHFullFamily.smooth χ b T hΔ M v e) (AdmissibleShortHFullFamily.support χ b T Δ M v e)

lemma tsum_spectrum (χ : DirichletCharacter ℂ q) (b : Bool) (T : ℝ)
    {Δ : ℝ} (hΔ : 0<Δ) (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs)
    (σ : Fin 4→ℝ) (t : Space 4) :
    (∑'k : Index 4,verticalSpectrum (AdmissibleShortPhysicalProfile.profile χ b T Δ M v e k) σ t)=
      verticalSpectrum (AdmissibleShortHFullFamily.profile χ b T Δ M v e) σ t :=
  PhysicalProfileSpectrum.tsum_spectrum (AdmissibleShortHFullFamily.smooth χ b T hΔ M v e)
    (AdmissibleShortHFullFamily.support χ b T Δ M v e) σ t

lemma integrable_spectrum_dominator (χ : DirichletCharacter ℂ q) (b : Bool) (T : ℝ)
    {Δ : ℝ} (hΔ : 0<Δ) (M K : ℕ) (v : DyadicTailSummation.Index) (e : Signs) (σ : Fin 4→ℝ) :
    Integrable (fun t : Space 4=>∑k∈packets 4 K,
      ‖verticalSpectrum (AdmissibleShortPhysicalProfile.profile χ b T Δ M v e k) σ t‖) :=
  PhysicalProfileSpectrum.integrable_dominator (AdmissibleShortHFullFamily.smooth χ b T hΔ M v e)
    (AdmissibleShortHFullFamily.support χ b T Δ M v e) σ

/-- Each actual physical packet retains the full sixteen-stratum residue sum. -/
lemma series_eq_residues (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (b : Bool) (T : ℝ) {Δ : ℝ} (hΔ : 0<Δ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4)
    {c : ℝ} (hc : 0<c) (hc1 : c<1/2) (τ : Fin 4→ℝ) (hτ : ∀i,1/2<τ i) :
    series χ b T Δ M v e k=((2*π:ℝ)^4:ℂ)⁻¹*
      (PrincipalResidueBound.residueSum χ (AdmissibleShortPhysicalProfile.profile χ b T Δ M v e k) c+
        ∫t : Space 4,verticalSpectrum (AdmissibleShortPhysicalProfile.profile χ b T Δ M v e k) τ t*
          SignedHDual.nonprincipal χ (AdmissibleShortHProfile.twist q b e) (verticalLine τ t)) :=
  WeightedHBound.sum_eq_residues hq χ hχ (AdmissibleShortHProfile.twist q b e)
    (AdmissibleShortPhysicalProfile.smooth χ b T hΔ M v e k) (fun _=>by norm_num)
    (AdmissibleShortPhysicalProfile.support_original χ b T Δ M v e k) hc hc1 τ hτ

lemma integrable_nonprincipal (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (b : Bool) (T : ℝ) {Δ : ℝ} (hΔ : 0<Δ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4)
    (τ : Fin 4→ℝ) (hτ : ∀i,1/2<τ i) :
    Integrable (fun t : Space 4=>verticalSpectrum (AdmissibleShortPhysicalProfile.profile χ b T Δ M v e k) τ t*
      SignedHDual.nonprincipal χ (AdmissibleShortHProfile.twist q b e) (verticalLine τ t)) :=
  ProductMellinShift.integrable_integrand hq χ hχ (AdmissibleShortHProfile.twist q b e)
    (AdmissibleShortPhysicalProfile.smooth χ b T hΔ M v e k) (fun _=>by norm_num)
    (AdmissibleShortPhysicalProfile.support_original χ b T Δ M v e k) τ hτ

/-- Exact whole finiteNEW decomposition occurs before any principal/nonprincipal projection. -/
lemma finite_eq (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (b : Bool) (T : ℝ) {Δ : ℝ} (hΔ : 0<Δ) (M K : ℕ) (hQ : 0≤(q:ℝ)*T)
    (hK : ∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K) :
    AdmissibleShortFiniteRestriction.finite χ b T Δ M=AdmissibleShortHFullFamily.zeroResidual χ b T Δ M+
      ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,∑k∈packets 4 K,series χ b T Δ M v e k := by
  rw [AdmissibleShortHFullFamily.finite_eq χ hχ b T Δ M hQ]
  simp_rw [sum_series χ b T hΔ M K hK]

/-- Genuine full-family spectral reconstruction, including every octant and every principal stratum. -/
lemma finite_spectral_eq (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (b : Bool) (T : ℝ) {Δ : ℝ} (hΔ : 0<Δ) (M K : ℕ) (hQ : 0≤(q:ℝ)*T)
    (hK : ∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K)
    {c : ℝ} (hc : 0<c) (hc1 : c<1/2) (τ : Fin 4→ℝ) (hτ : ∀i,1/2<τ i) :
    AdmissibleShortFiniteRestriction.finite χ b T Δ M=AdmissibleShortHFullFamily.zeroResidual χ b T Δ M+
      ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,∑k∈packets 4 K,
        ((2*π:ℝ)^4:ℂ)⁻¹*
          (PrincipalResidueBound.residueSum χ (AdmissibleShortPhysicalProfile.profile χ b T Δ M v e k) c+
            ∫t : Space 4,verticalSpectrum (AdmissibleShortPhysicalProfile.profile χ b T Δ M v e k) τ t*
              SignedHDual.nonprincipal χ (AdmissibleShortHProfile.twist q b e) (verticalLine τ t)) := by
  rw [finite_eq χ hχ b T hΔ M K hQ hK]
  simp_rw [series_eq_residues hq χ hχ b T hΔ M _ _ _ hc hc1 τ hτ]

end DirichletWeylBound.AdmissibleShortPhysicalSpectrum
