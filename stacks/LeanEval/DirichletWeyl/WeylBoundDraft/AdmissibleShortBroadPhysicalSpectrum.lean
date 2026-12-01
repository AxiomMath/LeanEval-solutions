module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadPhysicalProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalProfileExchange
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalProfileSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedHBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadHReplacement

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortBroadPhysicalSpectrum
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open scoped ContDiff

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
lemma support_broad (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ)
    (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4) :
    Function.support (AdmissibleShortBroadPhysicalProfile.profile χ b T Δ M v e k)⊆
      box (fun _=>1/2) (fun i=>2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)) :=
  (PhysicalProfileDyadic.support_subset _ _).trans
    (AdmissibleShortBroadPhysicalProfile.broad_support χ b T Δ M v e)

/-- A constituent is the literal broad H series of the smooth physical packet. -/
def series (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4) : ℂ :=
  ∑'z : GlobalHSeries.Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
    (AdmissibleShortBroadPhysicalProfile.profile χ b T Δ M v e k) z

lemma summable_norm_joint (χ : DirichletCharacter ℂ q) (b : Bool) (T : ℝ)
    {Δ : ℝ} (hΔ : 0<Δ) (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs) :
    Summable (fun p : Index 4×GlobalHSeries.Index=>
      ‖HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
        (AdmissibleShortBroadPhysicalProfile.profile χ b T Δ M v e p.1) p.2‖) :=
  PhysicalProfileExchange.summable_norm_joint χ (AdmissibleShortHProfile.twist q b e)
    (AdmissibleShortBroadHProfile.smooth_broad χ b T hΔ M v e) (AdmissibleShortBroadPhysicalProfile.broad_support χ b T Δ M v e)

lemma sum_series (χ : DirichletCharacter ℂ q) (b : Bool) (T : ℝ)
    {Δ : ℝ} (hΔ : 0<Δ) (M K : ℕ)
    (hK : ∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K)
    (v : DyadicTailSummation.Index) (e : Signs) :
    (∑k∈packets 4 K,series χ b T Δ M v e k)=
      ∑'z : GlobalHSeries.Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
        (AdmissibleShortBroadHProfile.broad χ b T Δ M v e) z :=
  PhysicalProfileExchange.sum_series χ (AdmissibleShortHProfile.twist q b e)
    (AdmissibleShortBroadHProfile.smooth_broad χ b T hΔ M v e) (AdmissibleShortBroadPhysicalProfile.broad_support χ b T Δ M v e) hK

lemma tsum_series (χ : DirichletCharacter ℂ q) (b : Bool) (T : ℝ)
    {Δ : ℝ} (hΔ : 0<Δ) (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs) :
    (∑'k : Index 4,series χ b T Δ M v e k)=
      ∑'z : GlobalHSeries.Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
        (AdmissibleShortBroadHProfile.broad χ b T Δ M v e) z :=
  PhysicalProfileExchange.tsum_series χ (AdmissibleShortHProfile.twist q b e)
    (AdmissibleShortBroadHProfile.smooth_broad χ b T hΔ M v e) (AdmissibleShortBroadPhysicalProfile.broad_support χ b T Δ M v e)

lemma tsum_spectrum (χ : DirichletCharacter ℂ q) (b : Bool) (T : ℝ)
    {Δ : ℝ} (hΔ : 0<Δ) (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs)
    (σ : Fin 4→ℝ) (t : Space 4) :
    (∑'k : Index 4,verticalSpectrum (AdmissibleShortBroadPhysicalProfile.profile χ b T Δ M v e k) σ t)=
      verticalSpectrum (AdmissibleShortBroadHProfile.broad χ b T Δ M v e) σ t :=
  PhysicalProfileSpectrum.tsum_spectrum (AdmissibleShortBroadHProfile.smooth_broad χ b T hΔ M v e)
    (AdmissibleShortBroadPhysicalProfile.broad_support χ b T Δ M v e) σ t

lemma integrable_spectrum_dominator (χ : DirichletCharacter ℂ q) (b : Bool) (T : ℝ)
    {Δ : ℝ} (hΔ : 0<Δ) (M K : ℕ) (v : DyadicTailSummation.Index) (e : Signs) (σ : Fin 4→ℝ) :
    Integrable (fun t : Space 4=>∑k∈packets 4 K,
      ‖verticalSpectrum (AdmissibleShortBroadPhysicalProfile.profile χ b T Δ M v e k) σ t‖) :=
  PhysicalProfileSpectrum.integrable_dominator (AdmissibleShortBroadHProfile.smooth_broad χ b T hΔ M v e)
    (AdmissibleShortBroadPhysicalProfile.broad_support χ b T Δ M v e) σ

/-- Each actual physical packet retains the full sixteen-stratum residue sum. -/
lemma series_eq_residues (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (b : Bool) (T : ℝ) {Δ : ℝ} (hΔ : 0<Δ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4)
    {c : ℝ} (hc : 0<c) (hc1 : c<1/2) (τ : Fin 4→ℝ) (hτ : ∀i,1/2<τ i) :
    series χ b T Δ M v e k=((2*π:ℝ)^4:ℂ)⁻¹*
      (PrincipalResidueBound.residueSum χ (AdmissibleShortBroadPhysicalProfile.profile χ b T Δ M v e k) c+
        ∫t : Space 4,verticalSpectrum (AdmissibleShortBroadPhysicalProfile.profile χ b T Δ M v e k) τ t*
          SignedHDual.nonprincipal χ (AdmissibleShortHProfile.twist q b e) (verticalLine τ t)) :=
  WeightedHBound.sum_eq_residues hq χ hχ (AdmissibleShortHProfile.twist q b e)
    (AdmissibleShortBroadPhysicalProfile.smooth χ b T hΔ M v e k) (fun _=>by norm_num)
    (support_broad χ b T Δ M v e k) hc hc1 τ hτ

lemma integrable_nonprincipal (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (b : Bool) (T : ℝ) {Δ : ℝ} (hΔ : 0<Δ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4)
    (τ : Fin 4→ℝ) (hτ : ∀i,1/2<τ i) :
    Integrable (fun t : Space 4=>verticalSpectrum (AdmissibleShortBroadPhysicalProfile.profile χ b T Δ M v e k) τ t*
      SignedHDual.nonprincipal χ (AdmissibleShortHProfile.twist q b e) (verticalLine τ t)) :=
  ProductMellinShift.integrable_integrand hq χ hχ (AdmissibleShortHProfile.twist q b e)
    (AdmissibleShortBroadPhysicalProfile.smooth χ b T hΔ M v e k) (fun _=>by norm_num)
    (support_broad χ b T Δ M v e k) τ hτ

/-- Exact whole original finiteNEW decomposition occurs before any principal/nonprincipal projection. -/
lemma finite_eq (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (b : Bool) (T : ℝ) {Δ : ℝ} (hΔ : 0<Δ) (M K : ℕ) (hQ : 0≤(q:ℝ)*T)
    (hK : ∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) :
    AdmissibleShortFiniteRestriction.finite χ b T Δ M=AdmissibleShortHFullFamily.zeroResidual χ b T Δ M+
      (∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,∑k∈packets 4 K,series χ b T Δ M v e k)-
      (AdmissibleShortBroadHReplacement.frequency χ b T Δ M+AdmissibleShortBroadHReplacement.modulus χ b T Δ M) := by
  rw [AdmissibleShortBroadHReplacement.finite_eq χ hχ b T Δ M hQ]
  unfold AdmissibleShortBroadHReplacement.broad
  simp_rw [sum_series χ b T hΔ M K hK]

/-- Genuine full-family spectral reconstruction, including every octant and every principal stratum. -/
lemma finite_spectral_eq (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (b : Bool) (T : ℝ) {Δ : ℝ} (hΔ : 0<Δ) (M K : ℕ) (hQ : 0≤(q:ℝ)*T)
    (hK : ∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K)
    {c : ℝ} (hc : 0<c) (hc1 : c<1/2) (τ : Fin 4→ℝ) (hτ : ∀i,1/2<τ i) :
    AdmissibleShortFiniteRestriction.finite χ b T Δ M=AdmissibleShortHFullFamily.zeroResidual χ b T Δ M+
      (∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,∑k∈packets 4 K,
        ((2*π:ℝ)^4:ℂ)⁻¹*
          (PrincipalResidueBound.residueSum χ (AdmissibleShortBroadPhysicalProfile.profile χ b T Δ M v e k) c+
            ∫t : Space 4,verticalSpectrum (AdmissibleShortBroadPhysicalProfile.profile χ b T Δ M v e k) τ t*
              SignedHDual.nonprincipal χ (AdmissibleShortHProfile.twist q b e) (verticalLine τ t)))-
      (AdmissibleShortBroadHReplacement.frequency χ b T Δ M+AdmissibleShortBroadHReplacement.modulus χ b T Δ M) := by
  rw [finite_eq χ hχ b T hΔ M K hQ hK]
  simp_rw [series_eq_residues hq χ hχ b T hΔ M _ _ _ hc hc1 τ hτ]

end DirichletWeylBound.AdmissibleShortBroadPhysicalSpectrum
