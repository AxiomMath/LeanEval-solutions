module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaPrincipalDomain
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaDomainPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedOddDomainPairing
open Matrix UpperHalfPlane TernaryThetaRamifiedOddPairing
open TernaryThetaPrincipalDomain HyperbolicQuotient MeasureTheory Set Filter
open scoped MatrixGroups Pointwise Topology

open TernaryThetaDomainPairing (AllCuspDecay)
variable {q : ℕ} [NeZero q]

lemma domain_bound (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hdecay : AllCuspDecay F) {K : Set ℍ} (hK : IsCompact K) :
    ∃B : ℝ,0≤B ∧ ∀z∈domain (q*q),∀τ∈K,‖pairing χ F z τ‖≤B := by
  let : Fintype (EffectiveModular ⧸ group (q*q)) := Fintype.ofFinite _
  have hi (i : EffectiveModular ⧸ group (q*q)) : ∃B : ℝ,0≤B ∧
      ∀z∈ModularGroup.fd,∀τ∈K,‖pairing χ F (TernaryThetaDomainPairing.tileMatrix (q*q) i • z) τ‖≤B := by
    obtain ⟨A,hA,b,hb,Y,hd⟩ := hdecay (TernaryThetaDomainPairing.tileMatrix (q*q) i)
    exact tile_bound χ F hF (TernaryThetaDomainPairing.tileMatrix (q*q) i) hA hb hd hK
  choose B hB hbound using hi
  refine ⟨∑i,B i,Finset.sum_nonneg (fun i _ => hB i),?_⟩
  intro z hz τ hτ
  obtain ⟨i,w,hw,rfl⟩ := Set.mem_iUnion.mp hz
  simpa only [TernaryThetaDomainPairing.tileMatrix_smul] using (hbound i w (ModularGroup.fdo_subset_fd hw) τ hτ).trans
    (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i))

lemma integrable_pairing (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hdecay : AllCuspDecay F) (τ : ℍ) :
    Integrable (fun z => pairing χ F z τ) (volume.restrict (domain (q*q))) := by
  obtain ⟨B,hB,hbound⟩ := domain_bound χ F hF hdecay (isCompact_singleton (x:=τ))
  have hcont : Continuous (fun z => pairing χ F z τ) :=
    (continuous_pairing χ F hF).comp (continuous_id.prodMk continuous_const)
  apply (integrableOn_const (volume_lt_top (q*q)).ne (C:=B)).mono' hcont.aestronglyMeasurable
  exact (ae_restrict_mem (measurableSet_domain (q*q))).mono
    (fun z hz => hbound z hz τ (mem_singleton τ))

/-- Actual unnormalized principal-domain period; absolute convergence is proved above. -/
def integral (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (τ : ℍ) : ℂ :=
  ∫z in domain (q*q),pairing χ F z τ

lemma continuous_integral (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hdecay : AllCuspDecay F) : Continuous (integral χ F) := by
  rw [continuous_iff_continuousAt]
  intro τ
  obtain ⟨K,hK,hKτ⟩ := exists_compact_mem_nhds τ
  obtain ⟨B,hB,hbound⟩ := domain_bound χ F hF hdecay hK
  apply continuousAt_of_dominated (bound:=fun _ : ℍ => B)
  · exact Filter.Eventually.of_forall (fun t =>
      ((continuous_pairing χ F hF).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
  · filter_upwards [hKτ] with t ht
    exact (ae_restrict_mem (measurableSet_domain (q*q))).mono (fun z hz => hbound z hz t ht)
  · exact integrableOn_const (volume_lt_top (q*q)).ne
  · exact Filter.Eventually.of_forall (fun z =>
      ((continuous_pairing χ F hF).comp (continuous_const.prodMk continuous_id)).continuousAt)

end DirichletWeylBound.TernaryThetaRamifiedOddDomainPairing
