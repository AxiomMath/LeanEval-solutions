module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalProfileDyadic
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHFullFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortPhysicalProfile
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open scoped ContDiff

/-- Four-coordinate dyadic localization of the literal original finite profile. -/
def profile {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : PhysicalProfileDyadic.Index 4) : Space 4→ℂ :=
  PhysicalProfileDyadic.packet (AdmissibleShortHFullFamily.profile χ b T Δ M v e) k

/-- One finite packet range works uniformly for all original d, spatial dyadics, octants and signs. -/
lemma exists_cutoff (q : ℕ) (T : ℝ) (M : ℕ) :
    ∃K : ℕ,∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K :=
  PhysicalProfileDyadic.exists_cutoff _

lemma smooth {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (T : ℝ)
    {Δ : ℝ} (hΔ : 0<Δ) (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs)
    (k : PhysicalProfileDyadic.Index 4) : ContDiff ℝ ∞ (profile χ b T Δ M v e k) :=
  PhysicalProfileDyadic.smooth_packet (AdmissibleShortHFullFamily.smooth χ b T hΔ M v e) k

lemma support_original {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ)
    (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs) (k : PhysicalProfileDyadic.Index 4) :
    Function.support (profile χ b T Δ M v e k)⊆
      box (fun _=>1/2) (fun i=>(AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1) :=
  (PhysicalProfileDyadic.support_subset _ _).trans (AdmissibleShortHFullFamily.support χ b T Δ M v e)

lemma support_scales {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ)
    (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs) (k : PhysicalProfileDyadic.Index 4) :
    Function.support (profile χ b T Δ M v e k)⊆
      box (fun i=>PhysicalProfileDyadic.scales k i/2) (fun i=>2*PhysicalProfileDyadic.scales k i) :=
  PhysicalProfileDyadic.support_scales _ _

lemma eq_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ) (M K : ℕ)
    (hK : ∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K)
    (v : DyadicTailSummation.Index) (e : Signs) {k : PhysicalProfileDyadic.Index 4}
    (hk : k∉PhysicalProfileDyadic.packets 4 K) : profile χ b T Δ M v e k=0 :=
  PhysicalProfileDyadic.packet_eq_zero (AdmissibleShortHFullFamily.support χ b T Δ M v e) hK hk

/-- Exact finite reconstruction of the entire original profile, not just a single sampled modulus. -/
lemma sum_profile {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ) (M K : ℕ)
    (hK : ∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K)
    (v : DyadicTailSummation.Index) (e : Signs) :
    (∑k∈PhysicalProfileDyadic.packets 4 K,profile χ b T Δ M v e k)=
      AdmissibleShortHFullFamily.profile χ b T Δ M v e :=
  PhysicalProfileDyadic.sum_packet (AdmissibleShortHFullFamily.support χ b T Δ M v e) hK

lemma tsum_profile {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) :
    (∑'k : PhysicalProfileDyadic.Index 4,profile χ b T Δ M v e k)=
      AdmissibleShortHFullFamily.profile χ b T Δ M v e :=
  PhysicalProfileDyadic.tsum_packet (AdmissibleShortHFullFamily.support χ b T Δ M v e)

/-- The literal arithmetic coefficient and original qphase are unchanged by localization. -/
lemma weightedTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ)
    (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs) (k : PhysicalProfileDyadic.Index 4)
    (z : GlobalHSeries.Index) :
    HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e) (profile χ b T Δ M v e k) z=
      (PhysicalProfileDyadic.weight k (HSeriesMellin.point z):ℂ)*
        HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
          (AdmissibleShortHFullFamily.profile χ b T Δ M v e) z := by
  unfold HSeriesMellin.weightedTerm profile PhysicalProfileDyadic.packet
  ring

/-- Each dyadic H constituent equals the true original selected Poisson term, with both finite
cutoffs and the true original d-coprimality coefficient present. -/
lemma sampled_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (b : Bool) (T Δ : ℝ) (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs)
    (k : PhysicalProfileDyadic.Index 4) (z : GlobalHSeries.Index) :
    HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e) (profile χ b T Δ M v e k) z=
      AdmissibleShortHFullFamily.coefficient q v*(PhysicalProfileDyadic.weight k (HSeriesMellin.point z):ℂ)*
        (PositiveFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) (HSeriesMellin.point z):ℂ)*
          AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2
            (octant e (HActualMellin.frequency z)) := by
  rw [weightedTerm,AdmissibleShortHFullFamily.weightedTerm]
  have h := AdmissibleShortHProfile.sampled_eq χ hχ b T Δ ((v.1+1:ℕ):ℝ) v.2 e
    (PositiveFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M)) z
  change _=HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
    (AdmissibleShortHFinite.profile χ b T Δ ((v.1+1:ℕ):ℝ) v.2 e (AdmissibleShortHFullFamily.cutoffs q T M)) z at h
  rw [←h]
  unfold AdmissibleShortHProfile.sampled AdmissibleShortDyadicPoisson.positiveTerm
  ring

end DirichletWeylBound.AdmissibleShortPhysicalProfile
