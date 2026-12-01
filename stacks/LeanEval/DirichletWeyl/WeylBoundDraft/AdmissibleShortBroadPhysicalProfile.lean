module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadHProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadUniformLogProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortBroadPhysicalProfile
open ProductMellin HOctantPoisson

/-- Literal four-coordinate dyadic localization of the broad original H profile. -/
def profile {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4) : Space 4→ℂ :=
  PhysicalProfileDyadic.packet (AdmissibleShortBroadHProfile.broad χ b T Δ M v e) k

lemma broad_support {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs) :
    Function.support (AdmissibleShortBroadHProfile.broad χ b T Δ M v e)⊆
      box (fun _=>1/2) (fun i=>2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)) := by
  intro x hx
  apply BroadFourCutoff.support (AdmissibleShortHFullFamily.cutoffs q T M)
  intro he
  exact hx (by simp [AdmissibleShortBroadHProfile.broad,AdmissibleShortBroadHProfile.withCutoff,
    AdmissibleShortHProfile.weight,he])

lemma exists_cutoff (q : ℕ)(T : ℝ)(M : ℕ) :
    ∃K : ℕ,∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K :=
  PhysicalProfileDyadic.exists_cutoff _

lemma smooth {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T : ℝ)
    {Δ : ℝ}(hΔ : 0<Δ)(M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4) :
    ContDiff ℝ ∞ (profile χ b T Δ M v e k) :=
  PhysicalProfileDyadic.smooth_packet (AdmissibleShortBroadHProfile.smooth_broad χ b T hΔ M v e) k

lemma sum_profile {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M K : ℕ)
    (hK : ∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K)
    (v : DyadicTailSummation.Index)(e : Signs) :
    (∑k∈PhysicalProfileDyadic.packets 4 K,profile χ b T Δ M v e k)=
      AdmissibleShortBroadHProfile.broad χ b T Δ M v e :=
  PhysicalProfileDyadic.sum_packet (broad_support χ b T Δ M v e) hK

lemma tsum_profile {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs) :
    (∑'k : PhysicalProfileDyadic.Index 4,profile χ b T Δ M v e k)=
      AdmissibleShortBroadHProfile.broad χ b T Δ M v e :=
  PhysicalProfileDyadic.tsum_packet (broad_support χ b T Δ M v e)

/-- Exact factorization of the actual dyadic H profile into the uniformly controlled Psi
and the original uncut analytic/arithmetic H factor. Both original kernel Booleans are retained. -/
lemma normalized_eq {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4)(z : Space 4) :
    profile χ b T Δ M v e k (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z)=
      BroadUniformLogProfile.family.value (AdmissibleShortHFullFamily.cutoffs q T M,k) z*
        AdmissibleShortBroadHProfile.withCutoff χ b T Δ v e (fun _=>1)
          (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z) := by
  rw [BroadUniformLogProfile.value_eq]
  unfold profile PhysicalProfileDyadic.packet AdmissibleShortBroadHProfile.broad
    AdmissibleShortBroadHProfile.withCutoff AdmissibleShortHProfile.weight
  push_cast
  ring

lemma sampled_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)
    (k : PhysicalProfileDyadic.Index 4)(z : GlobalHSeries.Index) :
    HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e) (profile χ b T Δ M v e k) z=
      AdmissibleShortHFullFamily.coefficient q v*(PhysicalProfileDyadic.weight k (HSeriesMellin.point z):ℂ)*
        (BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) (HSeriesMellin.point z):ℂ)*
          AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2
            (octant e (HActualMellin.frequency z)) := by
  have he : HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e) (profile χ b T Δ M v e k) z=
      (PhysicalProfileDyadic.weight k (HSeriesMellin.point z):ℂ)*
        HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
          (AdmissibleShortBroadHProfile.broad χ b T Δ M v e) z := by
    unfold HSeriesMellin.weightedTerm profile PhysicalProfileDyadic.packet
    ring
  rw [he,AdmissibleShortBroadHProfile.broad,AdmissibleShortBroadHProfile.sampled_withCutoff χ hχ]
  ring
end DirichletWeylBound.AdmissibleShortBroadPhysicalProfile
