module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiFiniteQuotients
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiInfinite
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiPresentationGenerators
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.ResidualFinite

@[expose] public section

open Group

namespace AbsoluteProfiniteRigidity.BianchiEtaRestriction

open CompletionReconstruct BianchiFiniteQuotients
open Submission.BianchiPresentationGenerators

noncomputable section

def etaBianchi : BianchiGroup 3 →* profiniteCompletion (BianchiGroup 3) :=
  (ProfiniteGrp.ProfiniteCompletion.eta (.mk (BianchiGroup 3))).hom

/-- Any group with a completion equivalent to the Bianchi completion is
infinite.  Otherwise its completion would be finite, contradicting the
faithful inclusion of the infinite Bianchi group in its completion. -/
theorem competitor_infinite
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃*
      profiniteCompletion Lambda) : Infinite Lambda := by
  apply not_finite_iff_infinite.mp
  intro hfinite
  letI : Finite Lambda := hfinite
  letI : ResiduallyFinite (BianchiGroup 3) :=
    Submission.bianchiGroup_residuallyFinite 3
  letI : Infinite (BianchiGroup 3) :=
    BianchiInfinite.infinite_bianchiGroup_three
  let eLambda := CompletionReconstruct.finiteMulEquivCompletion Lambda
  let j : BianchiGroup 3 → Lambda := fun g ↦
    eLambda.symm
      (e (ProfiniteGrp.ProfiniteCompletion.etaFn
        (.mk (BianchiGroup 3)) g))
  have heta : Function.Injective
      (ProfiniteGrp.ProfiniteCompletion.etaFn
        (.mk (BianchiGroup 3))) :=
    (ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite
      (.mk (BianchiGroup 3))).2 (by infer_instance)
  have hj : Function.Injective j :=
    eLambda.symm.injective.comp (e.injective.comp heta)
  exact Infinite.not_finite (Finite.of_injective j hj)

/-- The exact one-sided restriction condition needed to turn the canonical
dense completion representation of a competitor into a discrete Bianchi
representation. -/
def LandsInEtaRange {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda) : Prop :=
  (completionRepresentation e).range ≤ etaBianchi.range

/-- For a finitely generated competitor, landing in the canonical Bianchi
copy has a finite certificate: it need only be checked on one finite
generating set. -/
def FiniteLandingCertificate {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda) : Prop :=
  ∃ t : Finset Lambda,
    Subgroup.closure (t : Set Lambda) = ⊤ ∧
      ∀ a ∈ t, ∃ g : BianchiGroup 3,
        completionRepresentation e a = etaBianchi g

theorem landsInEtaRange_of_finiteCertificate
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (hcert : FiniteLandingCertificate e) : LandsInEtaRange e := by
  rcases hcert with ⟨t, ht, hland⟩
  let f : Lambda →* profiniteCompletion (BianchiGroup 3) :=
    completionRepresentation e
  let K : Subgroup Lambda := etaBianchi.range.comap f
  have hK : K = ⊤ := by
    apply top_unique
    rw [← ht, Subgroup.closure_le]
    intro a ha
    obtain ⟨g, hg⟩ := hland a ha
    change f a ∈ etaBianchi.range
    exact ⟨g, hg.symm⟩
  intro q hq
  obtain ⟨a, rfl⟩ := hq
  have ha : a ∈ K := by rw [hK]; trivial
  exact ha

theorem finiteLandingCertificate_of_landsInEtaRange
    {Lambda : Type} [Group Lambda] [Group.FG Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (hland : LandsInEtaRange e) : FiniteLandingCertificate e := by
  obtain ⟨_, t, -, ht⟩ := Group.fg_iff'.mp (inferInstance : Group.FG Lambda)
  refine ⟨t, ht, ?_⟩
  intro a ha
  have hmem : completionRepresentation e a ∈ etaBianchi.range :=
    hland ⟨a, rfl⟩
  obtain ⟨g, hg⟩ := hmem
  exact ⟨g, hg.symm⟩

/-- Thus, under finite generation, the global range inclusion is equivalent
to the finite generator certificate. -/
theorem landsInEtaRange_iff_finiteLandingCertificate
    {Lambda : Type} [Group Lambda] [Group.FG Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda) :
    LandsInEtaRange e ↔ FiniteLandingCertificate e :=
  ⟨finiteLandingCertificate_of_landsInEtaRange e,
    landsInEtaRange_of_finiteCertificate e⟩

/-- Restrict the completion representation to the canonical copy of the
Bianchi group.  Residual finiteness makes that copy equivalent to the
original discrete group. -/
def restrictedRepresentation
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (hland : LandsInEtaRange e) : Lambda →* BianchiGroup 3 := by
  letI : ResiduallyFinite (BianchiGroup 3) :=
    Submission.bianchiGroup_residuallyFinite 3
  let f : Lambda →* profiniteCompletion (BianchiGroup 3) :=
    completionRepresentation e
  let f' : Lambda →* etaBianchi.range :=
    f.codRestrict etaBianchi.range (fun a ↦ hland ⟨a, rfl⟩)
  exact (etaRangeMulEquiv (BianchiGroup 3)).symm.toMonoidHom.comp f'

/-- The restricted map really is the original completion representation
after re-embedding the Bianchi group in its completion. -/
theorem eta_restrictedRepresentation
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (hland : LandsInEtaRange e) (a : Lambda) :
    etaBianchi (restrictedRepresentation e hland a) =
      completionRepresentation e a := by
  letI : ResiduallyFinite (BianchiGroup 3) :=
    Submission.bianchiGroup_residuallyFinite 3
  let f : Lambda →* profiniteCompletion (BianchiGroup 3) :=
    completionRepresentation e
  let f' : Lambda →* etaBianchi.range :=
    f.codRestrict etaBianchi.range (fun b ↦ hland ⟨b, rfl⟩)
  have h := (etaRangeMulEquiv (BianchiGroup 3)).apply_symm_apply (f' a)
  exact congrArg Subtype.val h

/-- Besides landing in the canonical discrete copy, it is enough that the
completion representation hit the three explicit presentation generators. -/
def HitsPresentationGenerators
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda) : Prop :=
  ∀ g ∈ ({x, y, z} : Set (BianchiGroup 3)),
    ∃ a : Lambda, completionRepresentation e a = etaBianchi g

/-- The exact target-facing surjectivity bridge: landing in the canonical
copy constructs a competitor homomorphism, while hitting `x,y,z` makes it
onto because those concrete matrices generate the Bianchi group. -/
theorem restrictedRepresentation_surjective
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (hland : LandsInEtaRange e)
    (hhit : HitsPresentationGenerators e) :
    Function.Surjective (restrictedRepresentation e hland) := by
  letI : ResiduallyFinite (BianchiGroup 3) :=
    Submission.bianchiGroup_residuallyFinite 3
  let rho : Lambda →* BianchiGroup 3 := restrictedRepresentation e hland
  have heta : Function.Injective etaBianchi :=
    (ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite
      (.mk (BianchiGroup 3))).2 (by infer_instance)
  rw [← MonoidHom.range_eq_top]
  apply top_unique
  rw [← bianchi_generators, Subgroup.closure_le]
  intro g hg
  obtain ⟨a, ha⟩ := hhit g hg
  refine ⟨a, ?_⟩
  apply heta
  rw [eta_restrictedRepresentation e hland]
  exact ha

/-- If the competitor is residually finite, the restricted representation
is automatically faithful; it is the composite of the faithful canonical
map with the completion equivalence. -/
theorem restrictedRepresentation_injective
    {Lambda : Type} [Group Lambda] [ResiduallyFinite Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (hland : LandsInEtaRange e) :
    Function.Injective (restrictedRepresentation e hland) := by
  intro a b hab
  apply injective_completionRepresentation e
  rw [← eta_restrictedRepresentation e hland a,
    ← eta_restrictedRepresentation e hland b, hab]

/-- The completion-compatible restricted representation has infinite image. -/
theorem restrictedRepresentation_range_infinite
    {Lambda : Type} [Group Lambda] [ResiduallyFinite Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (hland : LandsInEtaRange e) :
    Infinite (restrictedRepresentation e hland).range := by
  letI : Infinite Lambda := competitor_infinite e.toMulEquiv
  exact Infinite.of_injective
    (restrictedRepresentation e hland).rangeRestrict
    ((MonoidHom.rangeRestrict_injective_iff).2
      (restrictedRepresentation_injective e hland))

/-- Packaged existence form used by the final Hopfian reduction. -/
theorem exists_surjective_bianchi_hom
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (hland : LandsInEtaRange e)
    (hhit : HitsPresentationGenerators e) :
    ∃ rho : Lambda →* BianchiGroup 3, Function.Surjective rho :=
  ⟨restrictedRepresentation e hland,
    restrictedRepresentation_surjective e hland hhit⟩

/-- The finite landing certificate together with exact hits of the three
presentation generators already gives the desired discrete equivalence. -/
theorem nonempty_mulEquiv_of_finiteLandingCertificate
    {Lambda : Type} [Group Lambda] [ResiduallyFinite Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (hcert : FiniteLandingCertificate e)
    (hhit : HitsPresentationGenerators e) :
    Nonempty (BianchiGroup 3 ≃* Lambda) := by
  let hland : LandsInEtaRange e :=
    landsInEtaRange_of_finiteCertificate e hcert
  let rho : Lambda →* BianchiGroup 3 := restrictedRepresentation e hland
  have hinj : Function.Injective rho :=
    restrictedRepresentation_injective e hland
  have hsurj : Function.Surjective rho :=
    restrictedRepresentation_surjective e hland hhit
  exact ⟨(MulEquiv.ofBijective rho ⟨hinj, hsurj⟩).symm⟩

/-- Allowing precomposition by an automorphism of the Bianchi completion
packages the strongest possible "change of marking" version of the missing
input. -/
def HasAligningCompletionAutomorphism
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda) : Prop :=
  ∃ alpha : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion (BianchiGroup 3),
    FiniteLandingCertificate (alpha.trans e) ∧
      HitsPresentationGenerators (alpha.trans e)

theorem completionRepresentation_trans
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (alpha : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion (BianchiGroup 3)) (a : Lambda) :
    completionRepresentation (alpha.trans e) a =
      alpha.symm (completionRepresentation e a) := by
  change (alpha.trans e).symm _ = alpha.symm (e.symm _)
  exact ContinuousMulEquiv.symm_trans_apply alpha e _

/-- Exact hits after changing the marking by `alpha` are equivalent to the
three marked Bianchi points lying in the `alpha`-translate of the original
dense competitor image.  This makes precise why density by itself does not
supply exact hits. -/
theorem hitsPresentationGenerators_trans_iff
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (alpha : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion (BianchiGroup 3)) :
    HitsPresentationGenerators (alpha.trans e) ↔
      ∀ g ∈ ({x, y, z} : Set (BianchiGroup 3)),
        alpha (etaBianchi g) ∈ (completionRepresentation e).range := by
  constructor
  · intro hhit g hg
    obtain ⟨a, ha⟩ := hhit g hg
    refine ⟨a, ?_⟩
    have h := congrArg alpha ha
    rw [completionRepresentation_trans e alpha a,
      alpha.apply_symm_apply] at h
    exact h
  · intro hmem g hg
    obtain ⟨a, ha⟩ := hmem g hg
    refine ⟨a, ?_⟩
    rw [completionRepresentation_trans e alpha a]
    have h := congrArg alpha.symm ha
    rw [alpha.symm_apply_apply] at h
    exact h

theorem nonempty_mulEquiv_of_aligningCompletionAutomorphism
    {Lambda : Type} [Group Lambda] [ResiduallyFinite Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (halign : HasAligningCompletionAutomorphism e) :
    Nonempty (BianchiGroup 3 ≃* Lambda) := by
  obtain ⟨alpha, hcert, hhit⟩ := halign
  exact nonempty_mulEquiv_of_finiteLandingCertificate
    (alpha.trans e) hcert hhit

end

end AbsoluteProfiniteRigidity.BianchiEtaRestriction
