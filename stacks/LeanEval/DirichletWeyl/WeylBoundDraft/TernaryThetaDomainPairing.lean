module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCuspPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaPrincipalDomain

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaDomainPairing
open Matrix UpperHalfPlane TernaryThetaDiscriminant TernaryThetaCuspPairing
open TernaryThetaPrincipalDomain HyperbolicQuotient MeasureTheory Set Filter
open scoped MatrixGroups Pointwise Topology

/-- An actual integral matrix for each of the finite principal-domain tiles. -/
def tileMatrix (N : ℕ) (i : EffectiveModular ⧸ group N) : SL(2,ℤ) :=
  (effectiveProjection_surjective (Quotient.out i)⁻¹).choose

lemma tileMatrix_smul (N : ℕ) (i : EffectiveModular ⧸ group N) (z : ℍ) :
    tileMatrix N i • z=(Quotient.out i)⁻¹ • z := by
  change effectiveProjection (tileMatrix N i) • z=_
  unfold tileMatrix
  rw [(effectiveProjection_surjective (Quotient.out i)⁻¹).choose_spec]

/-- Every cusp condition remains a statement about the actual supplied function. -/
def AllCuspDecay (F : ℍ→ℂ) : Prop := ∀σ : SL(2,ℤ),∃A : ℝ,0≤A ∧ ∃b : ℝ,0<b ∧ ∃Y : ℝ,
  ∀z : ℍ,Y≤z.im → ‖F (σ • z)‖≤A*Real.exp (-b*z.im)

lemma domain_bound (N : ℕ) [NeZero N] (F : ℍ→ℂ) (hF : Continuous F)
    (r : Residues N) (hdecay : AllCuspDecay F) {K : Set ℍ} (hK : IsCompact K) :
    ∃B : ℝ,0≤B ∧ ∀z∈domain N,∀τ∈K,‖pairing N F r z τ‖≤B := by
  let : Fintype (EffectiveModular ⧸ group N) := Fintype.ofFinite _
  have hi (i : EffectiveModular ⧸ group N) : ∃B : ℝ,0≤B ∧
      ∀z∈ModularGroup.fd,∀τ∈K,‖pairing N F r (tileMatrix N i • z) τ‖≤B := by
    obtain ⟨A,hA,b,hb,Y,hd⟩ := hdecay (tileMatrix N i)
    exact tile_bound N F hF r (tileMatrix N i) hA hb hd hK
  choose B hB hbound using hi
  refine ⟨∑i,B i,Finset.sum_nonneg (fun i _ => hB i),?_⟩
  intro z hz τ hτ
  obtain ⟨i,w,hw,rfl⟩ := Set.mem_iUnion.mp hz
  simpa only [tileMatrix_smul] using (hbound i w (ModularGroup.fdo_subset_fd hw) τ hτ).trans
    (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i))

lemma integrable_pairing (N : ℕ) [NeZero N] (F : ℍ→ℂ) (hF : Continuous F)
    (r : Residues N) (hdecay : AllCuspDecay F) (τ : ℍ) :
    Integrable (fun z => pairing N F r z τ) (volume.restrict (domain N)) := by
  obtain ⟨B,hB,hbound⟩ := domain_bound N F hF r hdecay (isCompact_singleton (x:=τ))
  have hcont : Continuous (fun z => pairing N F r z τ) :=
    (continuous_pairing N F hF r).comp (continuous_id.prodMk continuous_const)
  apply (integrableOn_const (volume_lt_top N).ne (C:=B)).mono' hcont.aestronglyMeasurable
  exact (ae_restrict_mem (measurableSet_domain N)).mono
    (fun z hz => hbound z hz τ (mem_singleton τ))

/-- Actual unnormalized principal-domain period; absolute convergence is proved above. -/
def integral (N : ℕ) (F : ℍ→ℂ) (r : Residues N) (τ : ℍ) : ℂ :=
  ∫z in domain N,pairing N F r z τ

lemma continuous_integral (N : ℕ) [NeZero N] (F : ℍ→ℂ) (hF : Continuous F)
    (r : Residues N) (hdecay : AllCuspDecay F) : Continuous (integral N F r) := by
  rw [continuous_iff_continuousAt]
  intro τ
  obtain ⟨K,hK,hKτ⟩ := exists_compact_mem_nhds τ
  obtain ⟨B,hB,hbound⟩ := domain_bound N F hF r hdecay hK
  apply continuousAt_of_dominated (bound:=fun _ : ℍ => B)
  · exact Filter.Eventually.of_forall (fun t =>
      ((continuous_pairing N F hF r).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
  · filter_upwards [hKτ] with t ht
    exact (ae_restrict_mem (measurableSet_domain N)).mono (fun z hz => hbound z hz t ht)
  · exact integrableOn_const (volume_lt_top N).ne
  · exact Filter.Eventually.of_forall (fun z =>
      ((continuous_pairing N F hF r).comp (continuous_const.prodMk continuous_id)).continuousAt)

end DirichletWeylBound.TernaryThetaDomainPairing
