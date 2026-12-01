module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceKerPair
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadPairProof
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDecomp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDataOfPts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.AbelianSchemeOfVariety
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceBridgeAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadHomMul
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceBridgeSecTransport
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceInvariance

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for `traceData_of_maxConstantPair`

Decomposition of the bridge `traceData_of_maxConstantPair` (TraceBridgeMain.lean):

* `TraceCompat`: the trace datum `Tr` (with `ι₀ : Tr.k₁ → k̄`) is identified with the constant pair
  `(B, τ)` over `k̄` at the level of points.
* `descend_constantPair_ge` (proved): spreading out with a prescribed subextension `m ≤ Tr.k₁`.
* `exists_Gk_decomp` (sorried): the `k̄`-level decomposition `s = τ₁(a) · g`, `g ∈ ⟨Gk⟩`, in terms
  of `Sec f J k̄`.
* `sec_eq_trace_mul_base` (sorried): `Sec(Ω) = τ₁(B₁(Ω)) · Sec(k̄)` for `Ω ⊇ k̄` algebraically closed
  (this is `sections_eq_trace_add`, transported).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k]

/-- The trace datum `Tr` (with `ι₀ : Tr.k₁ → k̄`) is identified with the constant pair `(B, τ)` over
`k̄` at the level of points: a natural group isomorphism `e' : B₁(θ ∘ ι₀) ≃ B(θ)` carrying
`Tr.τ` to the point-level pair `ptsPairOfSch` of `τ`. -/
def TraceCompat (f : k[X]) (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J]
    (kbar : Type u) [Field kbar] [Algebra k kbar]
    (B : Over (Spec (CommRingCat.of kbar))) [GrpObj B]
    (τ : (baseChangeFun kbar (kbar ⊗[k] Localization.Away f)).obj B ⟶ (Jbar kbar J))
    (hm : IsMonHom τ) (Tr : TraceData f J) (ι₀ : Tr.k₁ →ₐ[k] kbar) : Prop :=
  letI : IsMonHom (show Bbc k kbar (Localization.Away f) B ⟶ Jbc k kbar (Localization.Away f) J
    from τ) := hm
  ∃ e' : ∀ {R : Type u} [CommRing R] (θ : kbar →+* R),
      PtsAt Tr.B (θ.comp ι₀.toRingHom) ≃* PtsAt B θ,
    (∀ {R R' : Type u} [CommRing R] [CommRing R'] (θ : kbar →+* R) (ρ : R →+* R')
        (x : PtsAt Tr.B (θ.comp ι₀.toRingHom)),
        e' (ρ.comp θ) (PtsAt.map Tr.B ρ (RingHom.comp_assoc ι₀.toRingHom θ ρ).symm x) =
          PtsAt.map B ρ rfl (e' θ x)) ∧
    ∀ {R : Type u} [CommRing R] (θ : kbar →+* R) (ψ : Localization.Away f →+* R)
        (hh : θ.comp (algebraMap k kbar) = ψ.comp (algebraMap k (Localization.Away f)))
        (x : PtsAt Tr.B (θ.comp ι₀.toRingHom)),
        (ptsPairOfSch k kbar (Localization.Away f) J B
          (show Bbc k kbar (Localization.Away f) B ⟶ Jbc k kbar (Localization.Away f) J from τ)).τ
            θ ψ hh (e' θ x) =
          Tr.τ (θ.comp ι₀.toRingHom) ψ (by rw [RingHom.comp_assoc]
                                           exact (by simpa [RingHom.comp_assoc] using hh)) x

/-- finite generic kernel of a scheme-level `τ : B × Spec (k̄ ⊗ A) ⟶ J_{k̄ ⊗ A}` gives the
point-level `PairGenericKernelFinite`. -/
theorem pairGKF_ptsPairOfSch {kbar : Type u} [Field kbar] [Algebra k kbar]
    (A : Type u) [CommRing A] [Algebra k A] [IsDomain (kbar ⊗[k] A)]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (B : Over (Spec (CommRingCat.of kbar))) [GrpObj B]
    (τ : Bbc k kbar A B ⟶ Jbc k kbar A J) [IsMonHom τ]
    (hτ : FiniteGenericKernel (U := (Over.mk (specStruct kbar (kbar ⊗[k] A)) :
      Over (Spec (CommRingCat.of kbar)))) (B := B) (𝒥 := Jbc k kbar A J) τ) :
    PairGenericKernelFinite (ptsPairOfSch k kbar A J B τ) := by
  obtain ⟨Ω, _, hΩ, χ, hχ⟩ := exists_algClosed_inj (kbar ⊗[k] A)
  let θ : kbar →+* Ω := χ.comp (algebraMap kbar (kbar ⊗[k] A))
  let ψ : A →+* Ω := χ.comp (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := A)).toRingHom
  have hc : θ.comp (algebraMap k kbar) = ψ.comp (algebraMap k A) := by
    ext c
    show χ (algebraMap kbar (kbar ⊗[k] A) (algebraMap k kbar c)) =
      χ ((Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := A)) (algebraMap k A c))
    congr 1
    simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_one_eq_one_tmul]
  have hψ : Function.Injective ψ :=
    hχ.comp (Algebra.TensorProduct.includeRight_injective (algebraMap k kbar).injective)
  refine ⟨Ω, inferInstance, hΩ, θ, ψ, hc, hψ, ?_⟩
  letI : Algebra kbar Ω := θ.toAlgebra
  letI : Algebra (kbar ⊗[k] A) Ω := χ.toAlgebra
  haveI : IsScalarTower kbar (kbar ⊗[k] A) Ω := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  have hfin : Finite {x : PtsAt B θ // evalAt τ (x : constPts B Ω) = 1} :=
    finite_kernel_pts B (Jbc k kbar A J) τ hτ θ χ hχ rfl
  refine Finite.of_injective (fun x : {x : PtsAt B θ // (ptsPairOfSch k kbar A J B τ).τ θ ψ hc x = 1} =>
    (⟨x.1, ?_⟩ : {x : PtsAt B θ // evalAt τ (x : constPts B Ω) = 1})) ?_
  · have h0 : evalSch k kbar A J B τ θ ψ hc x.1 = 1 := x.2
    have hω : tensLift k kbar A θ ψ hc = χ :=
      (tensLift_unique k kbar A θ ψ hc χ rfl rfl).symm
    have h1 : pullProj (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := A)).toRingHom J
        χ rfl (pullLift (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := kbar) (B := A)) B χ
          rfl x.1 ≫ τ) = 1 := by
      exact (evalOmega_congr_omega _ _ B J τ χ _ hω.symm rfl (tensLift_left k kbar A θ ψ hc)
        rfl (tensLift_right k kbar A θ ψ hc) x.1).trans h0
    have h2 : pullLift (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := kbar) (B := A)) B χ
          rfl x.1 ≫ τ = 1 := by
      apply pullProj_injective _ J χ rfl
      rw [h1, pullProj_one]
    rw [evalAt_eq_pullLift A J B τ χ x.1]
    exact h2
  · intro x y hxy
    exact Subtype.ext (congrArg (fun z : {x : PtsAt B θ // evalAt τ (x : constPts B Ω) = 1} => z.1) hxy)

/-- **Spreading out of the constant pair with a prescribed subextension.** Variant of
`descend_constantPair` where the finite subextension `Tr.k₁ ⊆ k̄` contains a given finite
subextension `m`, and with the compatibility of `τ₁` and `τ` (`TraceCompat`). -/
theorem descend_constantPair_ge [CharZero k] (f : k[X]) (hf : f ≠ 0)
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J] [IsCommMonObj J]
    [IsAbelianScheme J]
    (kbar : Type u) [Field kbar] [IsAlgClosed kbar] [Algebra k kbar] [Algebra.IsAlgebraic k kbar]
    [IsDomain (kbar ⊗[k] Localization.Away f)] [Algebra.Smooth kbar (kbar ⊗[k] Localization.Away f)]
    (B : Over (Spec (CommRingCat.of kbar))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun kbar (kbar ⊗[k] Localization.Away f)).obj B ⟶ (Jbar kbar J))
    (hτ : @IsMaxConstantPair' kbar _ (kbar ⊗[k] Localization.Away f) _ _
      (Jbar kbar J) (Jbar.grp kbar J) B _ τ)
    (m : IntermediateField k kbar) [FiniteDimensional k m] :
    ∃ (Tr : TraceData f J) (ι₀ : Tr.k₁ →ₐ[k] kbar) (ε : m →ₐ[k] Tr.k₁),
      ι₀.comp ε = m.val ∧ GenericKernelFinite Tr ∧
      TraceCompat f J kbar B τ hτ.isConstantPair.isMonHom Tr ι₀ := by
  haveI : IsAbelianVariety kbar B := hτ.isConstantPair.abelianVariety
  haveI : IsMonHom τ := hτ.isConstantPair.isMonHom
  let τ' : Bbc k kbar (Localization.Away f) B ⟶ Jbc k kbar (Localization.Away f) J := τ
  haveI : IsMonHom τ' := ‹IsMonHom τ›
  let P' := ptsPairOfSch k kbar (Localization.Away f) J B τ'
  haveI : LocallyOfFinitePresentation J.hom := inferInstance
  haveI : Algebra.FiniteType k (Localization.Away f) := inferInstance
  obtain ⟨k₁, hmk, hfd, B₁, g₁, c₁, hab₁, P₁, e, he_nat, he_tau⟩ :=
    spread_pair_ge k kbar (Localization.Away f) J B P' m
  haveI := hfd
  haveI := c₁
  haveI := isAbelianScheme_of_isAbelianVariety k₁ B₁
  let Tr : TraceData f J := TD.mk f J k₁ B₁ P₁
  have he'_tau : ∀ {R : Type u} [CommRing R] (θ : kbar →+* R) (ψ : Localization.Away f →+* R)
      (hh : θ.comp (algebraMap k kbar) = ψ.comp (algebraMap k (Localization.Away f)))
      (x : PtsAt Tr.B (θ.comp k₁.val.toRingHom)),
      P'.τ θ ψ hh (e θ x) =
        Tr.τ (θ.comp k₁.val.toRingHom) ψ
          (show (θ.comp k₁.val.toRingHom).comp (algebraMap k k₁) = _ by
            rw [RingHom.comp_assoc]; exact (by simpa [RingHom.comp_assoc] using hh)) x :=
    fun θ ψ hh x => (he_tau θ ψ hh x).trans (TD.mk_τ f J k₁ B₁ P₁ _ ψ _ x).symm
  have hP : PairGenericKernelFinite P' :=
    pairGKF_ptsPairOfSch (Localization.Away f) J B τ' hτ.isConstantPair.finiteGenericKernel
  refine ⟨Tr, k₁.val, IntermediateField.inclusion hmk, rfl,
    genericKernelFinite_of_pair f hf J Tr kbar k₁.val B P' (fun θ => e θ) he'_tau hP,
    fun θ => e θ, fun θ ρ x => he_nat θ ρ x, fun θ ψ hh x => he'_tau θ ψ hh x⟩

/-- Naturality of the constant sections `τSec` in the field of rationality `L`, for an arbitrary
`L`-point `x` of `B₁` (generalising `TraceData.τSec_natural`). -/
theorem TraceData.τSec_map {f : k[X]} {J : Over (Spec (CommRingCat.of (Localization.Away f)))}
    [GrpObj J] (Tr : TraceData f J) {L L' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    (ι : L →ₐ[k] L') (θ : Tr.k₁ →+* L) (hθ : θ.comp (algebraMap k Tr.k₁) = algebraMap k L)
    (θ' : Tr.k₁ →+* L') (hθ' : θ'.comp (algebraMap k Tr.k₁) = algebraMap k L')
    (hι : ι.toRingHom.comp θ = θ') (x : PtsAt Tr.B θ) :
    SecMap f J ι (Tr.τSec L θ hθ x) =
      Tr.τSec L' θ' hθ' (PtsAt.map Tr.B ι.toRingHom hι x) := by
  subst hι
  have e2 : (mapT f ι).toRingHom.comp ((algebraMap L (L ⊗[k] Localization.Away f)).comp θ) =
      (algebraMap L' (L' ⊗[k] Localization.Away f)).comp (ι.toRingHom.comp θ) := by
    rw [← RingHom.comp_assoc, ← RingHom.comp_assoc]
    congr 1
  have key := Tr.nat ((algebraMap L (L ⊗[k] Localization.Away f)).comp θ) (inclA f L)
    (Tr.compat_L L θ hθ) (mapT f ι).toRingHom
    ((algebraMap L' (L' ⊗[k] Localization.Away f)).comp (ι.toRingHom.comp θ)) (inclA f L')
    e2 (mapT_comp_inclA f ι) (Tr.compat_L L' _ hθ')
    (PtsAt.map Tr.B (algebraMap L (L ⊗[k] Localization.Away f)) rfl x)
  simp only [TraceData.τSec, SecMap, MonoidHom.comp_apply]
  rw [PtsAt.map_map] at key ⊢
  rw [← key]
  congr 1

/-- `pullProj` as a monoid homomorphism. -/
def pullProjHom {K T R : Type u} [CommRing K] [CommRing T] [CommRing R] (i : K →+* T)
    (A : Over (Spec (CommRingCat.of K))) [GrpObj A] (ω : T →+* R) {θ : K →+* R}
    (hθ : ω.comp i = θ) : PtsAt (BbcG i A) ω →* PtsAt A θ where
  toFun := pullProj i A ω hθ
  map_one' := pullProj_one i A ω hθ
  map_mul' := pullProj_mul i A ω hθ

/-- The group homomorphism `J̄(Ā) → J(k̄ ⊗_k A)` (sections of the base change to the sections
`Sec f J k̄`), given by `pullProj` at `ω = id`. -/
def sectionsToSec (f : k[X]) (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J]
    (kbar : Type u) [Field kbar] [Algebra k kbar] :
    Sections (Jbar kbar J) →* Sec f J kbar :=
  (pullProjHom (Algebra.TensorProduct.includeRight (R := k) (A := kbar)
    (B := Localization.Away f)).toRingHom J (RingHom.id _) (RingHom.id_comp _)).comp
    (PtsAt.ofSection (Jbar kbar J) (RingHom.id _))

/-- `PtsAt.map` along a ring map with a left inverse is injective. -/
theorem ptsMap_injective_of_retraction {A B B' : Type u} [CommRing A] [CommRing B] [CommRing B']
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] {ψ : A →+* B} {ψ' : A →+* B'}
    (ρ : B →+* B') (h : ρ.comp ψ = ψ') (μ : B' →+* B) (hμ : μ.comp ρ = RingHom.id B) :
    Function.Injective (PtsAt.map J ρ h) := by
  intro x y hxy
  have h' : μ.comp ψ' = ψ := by rw [← h, ← RingHom.comp_assoc, hμ, RingHom.id_comp]
  have key : ∀ w : PtsAt J ψ, PtsAt.map J μ h' (PtsAt.map J ρ h w) = w := by
    intro w
    rw [PtsAt.map_map, PtsAt.map_congr J hμ _ (RingHom.id_comp ψ) w]
    exact PtsAt.map_id J w
  rw [← key x, ← key y, hxy]

/-- Evaluation of the scheme-level `τ` on an `R`-point of `B` at `ω = id`. -/
theorem evalSch_algebraMap_eq (f : k[X])
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J]
    (kbar : Type u) [Field kbar] [Algebra k kbar]
    (B : Over (Spec (CommRingCat.of kbar))) [GrpObj B]
    (τ : (baseChangeFun kbar (kbar ⊗[k] Localization.Away f)).obj B ⟶ (Jbar kbar J))
    (hh : (algebraMap kbar (kbar ⊗[k] Localization.Away f)).comp (algebraMap k kbar) =
      (inclA f kbar).comp (algebraMap k (Localization.Away f)))
    (a : PtsAt B (RingHom.id kbar)) :
    evalSch k kbar (Localization.Away f) J B
      (show Bbc k kbar (Localization.Away f) B ⟶ Jbc k kbar (Localization.Away f) J from τ)
      (algebraMap kbar (kbar ⊗[k] Localization.Away f)) (inclA f kbar) hh
      (PtsAt.map B (algebraMap kbar (kbar ⊗[k] Localization.Away f)) (RingHom.comp_id _) a) =
    pullProj (Algebra.TensorProduct.includeRight (R := k) (A := kbar)
      (B := Localization.Away f)).toRingHom J (RingHom.id _) (RingHom.id_comp _)
      (evalAt (A' := kbar ⊗[k] Localization.Away f) τ
        (constPtsMap (Algebra.ofId kbar (kbar ⊗[k] Localization.Away f)) a)) := by
  have hω : RingHom.id (kbar ⊗[k] Localization.Away f) =
      tensLift k kbar (Localization.Away f) (algebraMap kbar _) (inclA f kbar) hh :=
    tensLift_unique k kbar (Localization.Away f) _ _ hh _ (by ext x; rfl) (by ext x; rfl)
  unfold evalSch
  refine (evalOmega_congr_omega _ _ B J _ _ (RingHom.id _) hω.symm
    (tensLift_left k kbar (Localization.Away f) _ _ hh) (RingHom.id_comp _)
    (tensLift_right k kbar (Localization.Away f) _ _ hh) (RingHom.id_comp _) _).trans ?_
  unfold evalOmega
  congr 1
  exact (evalAt_eq_pullLift (Localization.Away f) J B τ (RingHom.id _)
    (PtsAt.map B (algebraMap kbar (kbar ⊗[k] Localization.Away f)) (RingHom.comp_id _) a)).symm

/-- `τ(b) ∈ 𝒥(Ā ⊗_K K)` is the image of `τ(b) ∈ 𝒥(Ā)` under `Ā → Ā ⊗_K K`
(copy of `ofSection_ptsToSections_evalAt` from `GGlueC`). -/
theorem traceAt_eq_map_evalAt {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra K A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (B : Over (Spec (CommRingCat.of K))) [GrpObj B]
    (τ : (baseChangeFun K A).obj B ⟶ J) (b : constPts B K)
    (hρ : (Algebra.TensorProduct.includeLeft : A →ₐ[K] TensorProduct K A K).toRingHom.comp
      (algebraMap A A) = baseChangeHom (k := K) (A := A) K) :
    traceAt B J τ b = PtsAt.map J
      (Algebra.TensorProduct.includeLeft : A →ₐ[K] TensorProduct K A K).toRingHom hρ
      (evalAt (A' := A) τ (constPtsMap (Algebra.ofId K A) b)) := by
  let ρ : A →ₐ[K] TensorProduct K A K := Algebra.TensorProduct.includeLeft
  have h2 := evalAt_natural (A := A) (A' := A) (A'' := TensorProduct K A K) ρ hρ τ
    (constPtsMap (Algebra.ofId K A) b)
  refine Eq.trans ?_ h2.symm
  rw [constPtsMap_comp]
  unfold traceAt
  congr 2
  apply AlgHom.ext
  intro x
  simp [ρ, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeft_apply, Algebra.algebraMap_eq_smul_one]
  rw [Algebra.TensorProduct.one_def, ← TensorProduct.tmul_smul, smul_eq_mul, mul_one]

/-- **Kbar-level decomposition (sub-lemma, sorried).**  Let `J̄(Ā) = τB(k̄)·⟨G⟩` (hypothesis `hfg` of
`traceData_of_maxConstantPair`).  Then there is a finite set `Gk ⊆ Sec f J k̄ = J(k̄ ⊗_k A)` (the image
of `G` under the group isomorphism `Sections J̄ ≃ J(k̄ ⊗_k A)` of the pullback adjunction) such that
for every trace datum `Tr` with `ι₀ : Tr.k₁ → k̄` compatible with `(B, τ)` (`TraceCompat`), every
`s ∈ Sec f J k̄` is `Tr.τSec(a) · g` with `a ∈ B₁(k̄)` and `g ∈ ⟨Gk⟩`.

Route: (a) `Ψ : PtsAt J̄ (baseChangeHom k̄) ≃* Sec f J k̄` (pullback adjunction `pullProj`/`pullLift`
of `TraceSpreadYonedaAux1`, then `PtsAt.map` along `Ā ⊗_{k̄} k̄ ≃ Ā`); `Gk = Ψ(ofSection G)`;
(b) `e'` of `TraceCompat` at `θ = id` is onto `constPts B k̄`, and `Ψ (traceAt τ a') = Tr.τSec (e'⁻¹ a')`
(`evalAt_eq_pullLift`, `TraceBridgeAux`).  Estimate: 4–6 h; splits into (a) and (b). -/
theorem exists_Gk_decomp [CharZero k] (f : k[X])
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J] [IsCommMonObj J]
    [IsAbelianScheme J]
    (kbar : Type u) [Field kbar] [IsAlgClosed kbar] [Algebra k kbar] [Algebra.IsAlgebraic k kbar]
    [IsDomain (kbar ⊗[k] Localization.Away f)] [Algebra.Smooth kbar (kbar ⊗[k] Localization.Away f)]
    (B : Over (Spec (CommRingCat.of kbar))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun kbar (kbar ⊗[k] Localization.Away f)).obj B ⟶ (Jbar kbar J))
    (hτ : @IsMaxConstantPair' kbar _ (kbar ⊗[k] Localization.Away f) _ _
      (Jbar kbar J) (Jbar.grp kbar J) B _ τ)
    (hfg : ∃ G : Finset (Sections ((Jbar kbar J))),
      ∀ s : Sections ((Jbar kbar J)),
        ∃ (a : constPts B kbar) (g : Sections ((Jbar kbar J))),
          g ∈ Subgroup.closure (G : Set _) ∧
          PtsAt.ofSection _ (baseChangeHom (k := kbar) (A := kbar ⊗[k] Localization.Away f) kbar) s =
            traceAt B _ τ a *
              PtsAt.ofSection _ (baseChangeHom (k := kbar) (A := kbar ⊗[k] Localization.Away f) kbar) g) :
    ∃ Gk : Finset (Sec f J kbar), ∀ (Tr : TraceData f J) (ι₀ : Tr.k₁ →ₐ[k] kbar),
      TraceCompat f J kbar B τ hτ.isConstantPair.isMonHom Tr ι₀ →
      ∀ s : Sec f J kbar, ∃ (a : PtsAt Tr.B ι₀.toRingHom) (g : Sec f J kbar),
        g ∈ Subgroup.closure (Gk : Set (Sec f J kbar)) ∧
        s = Tr.τSec kbar ι₀.toRingHom ι₀.comp_algebraMap a * g := by
  classical
  obtain ⟨G, hG⟩ := hfg
  refine ⟨G.image (sectionsToSec f J kbar), ?_⟩
  intro Tr ι₀ hc s
  obtain ⟨e', he'nat, he'τ⟩ := hc
  let Ab := kbar ⊗[k] Localization.Away f
  let ιJ := (Algebra.TensorProduct.includeRight (R := k) (A := kbar)
    (B := Localization.Away f)).toRingHom
  let P : PtsAt (Jbar kbar J) (algebraMap Ab Ab) :=
    pullLift ιJ J (RingHom.id Ab) (RingHom.id_comp _) s
  obtain ⟨a, g, hg, hEq⟩ := hG (ptsToSections P)
  let ρ' : Ab →+* TensorProduct kbar Ab kbar :=
    (Algebra.TensorProduct.includeLeft : Ab →ₐ[kbar] TensorProduct kbar Ab kbar).toRingHom
  have hρ : ρ'.comp (algebraMap Ab Ab) = baseChangeHom (k := kbar) (A := Ab) kbar := by
    exact RingHom.ext fun x => rfl
  let pa : PtsAt (Jbar kbar J) (algebraMap Ab Ab) :=
    evalAt (A' := Ab) τ (constPtsMap (Algebra.ofId kbar Ab) a)
  have h1 : PtsAt.ofSection _ (baseChangeHom (k := kbar) (A := Ab) kbar) (ptsToSections P) =
      PtsAt.map _ ρ' hρ P := by
    rw [← PtsAt.map_ofSection _ ρ' hρ, ofSection_ptsToSections]
  have h2 : traceAt B _ τ a = PtsAt.map _ ρ' hρ pa := by
    exact traceAt_eq_map_evalAt (Jbar kbar J) B τ a hρ
  have h3 : PtsAt.ofSection _ (baseChangeHom (k := kbar) (A := Ab) kbar) g =
      PtsAt.map _ ρ' hρ (PtsAt.ofSection _ (algebraMap Ab Ab) g) :=
    (PtsAt.map_ofSection _ ρ' hρ g).symm
  have hinj : Function.Injective (PtsAt.map (Jbar kbar J) ρ' hρ) :=
    ptsMap_injective_of_retraction _ ρ'  hρ
      (Algebra.TensorProduct.rid kbar Ab Ab).toAlgHom.toRingHom (RingHom.ext fun x => by simp [ρ'])
  have hP : P = pa * PtsAt.ofSection _ (algebraMap Ab Ab) g := by
    apply hinj
    rw [map_mul, ← h1, ← h2, ← h3]
    exact hEq
  -- the trace part
  let a₀ : PtsAt B (RingHom.id kbar) := a
  let a'' : PtsAt Tr.B ι₀.toRingHom := (e' (RingHom.id kbar)).symm a₀
  have hhh : (algebraMap kbar Ab).comp (algebraMap k kbar) =
      (inclA f kbar).comp (algebraMap k (Localization.Away f)) := by
    ext x
    simp [inclA, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_one_eq_one_tmul]
    exact (IsScalarTower.algebraMap_apply k kbar Ab x).symm
  have hτs : Tr.τSec kbar ι₀.toRingHom ι₀.comp_algebraMap a'' =
      pullProj ιJ J (RingHom.id Ab) (RingHom.id_comp _) pa := by
    rw [← evalSch_algebraMap_eq f J kbar B τ hhh a₀]
    have h5 := he'τ (algebraMap kbar Ab) (inclA f kbar) hhh
      (PtsAt.map Tr.B (algebraMap kbar Ab) rfl a'')
    have hn := he'nat (RingHom.id kbar) (algebraMap kbar Ab) a''
    have h6 : e' (algebraMap kbar Ab) (PtsAt.map Tr.B (algebraMap kbar Ab) rfl a'') =
        PtsAt.map B (algebraMap kbar Ab) (RingHom.comp_id _) a₀ := by
      refine hn.trans ?_
      congr 1
      exact (e' (RingHom.id kbar)).apply_symm_apply a₀
    refine Eq.trans ?_ (congrArg _ h6)
    exact h5.symm
  refine ⟨a'', sectionsToSec f J kbar g, ?_, ?_⟩
  · rw [Finset.coe_image, ← MonoidHom.map_closure]
    exact Subgroup.mem_map_of_mem _ hg
  · rw [hτs]
    refine (pullProj_pullLift ιJ J (RingHom.id Ab) (RingHom.id_comp _) s).symm.trans ?_
    change pullProjHom ιJ J (RingHom.id Ab) (RingHom.id_comp _) P = _
    rw [hP, map_mul]
    rfl

/-- **Invariance of the trace under extension of algebraically closed fields (sub-lemma, sorried).**
For `ι : k̄ → Ω` with `Ω` algebraically closed, every `s ∈ Sec f J Ω = J(Ω ⊗_k A)` is
`Tr.τSec(a) · SecMap ι g` with `a ∈ B₁(Ω)` and `g ∈ Sec f J k̄`.

Route: `sections_eq_trace_add` (TraceInvariance.lean) for `k̄`, `A := Ā = k̄ ⊗_k A` and `Ω` as a
`k̄`-algebra gives `s' = traceAt τ a · ofSection g`; transport along `Ā ⊗_{k̄} Ω ≃ Ω ⊗_k A`
(`deltaEquiv`, TraceBridgeTransport) and use `TraceCompat` to rewrite `traceAt τ a` as
`Tr.τSec (e'⁻¹ a)`.  Estimate: 4–6 h. -/
theorem sec_eq_trace_mul_base [CharZero k] (f : k[X])
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J] [IsCommMonObj J]
    [IsAbelianScheme J]
    (kbar : Type u) [Field kbar] [IsAlgClosed kbar] [Algebra k kbar] [Algebra.IsAlgebraic k kbar]
    [IsDomain (kbar ⊗[k] Localization.Away f)] [Algebra.Smooth kbar (kbar ⊗[k] Localization.Away f)]
    (B : Over (Spec (CommRingCat.of kbar))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun kbar (kbar ⊗[k] Localization.Away f)).obj B ⟶ (Jbar kbar J))
    (hτ : @IsMaxConstantPair' kbar _ (kbar ⊗[k] Localization.Away f) _ _
      (Jbar kbar J) (Jbar.grp kbar J) B _ τ)
    (Tr : TraceData f J) (ι₀ : Tr.k₁ →ₐ[k] kbar)
    (hc : TraceCompat f J kbar B τ hτ.isConstantPair.isMonHom Tr ι₀)
    (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (ι : kbar →ₐ[k] Ω) (s : Sec f J Ω) :
    ∃ (a : PtsAt Tr.B (ι.comp ι₀).toRingHom) (g : Sec f J kbar),
      s = Tr.τSec Ω (ι.comp ι₀).toRingHom (ι.comp ι₀).comp_algebraMap a * SecMap f J ι g := by
  letI : Algebra kbar Ω := ι.toRingHom.toAlgebra
  haveI : IsScalarTower k kbar Ω := IsScalarTower.of_algebraMap_eq (fun x => (ι.commutes x).symm)
  haveI : CharZero kbar := charZero_of_injective_algebraMap (algebraMap k kbar).injective
  haveI : IsAbelianScheme (Jbar kbar J) := isAbelianScheme_pullback _ J
  haveI : IsCommMonObj (Jbar kbar J) := pullback_isCommMonObj _ J
  let i : Localization.Away f →+* kbar ⊗[k] Localization.Away f :=
    (Algebra.TensorProduct.includeRight (R := k) (A := kbar) (B := Localization.Away f)).toRingHom
  let δ := (deltaEquiv (k := k) kbar Ω (Localization.Away f)).toRingEquiv
  let ωT : kbar ⊗[k] Localization.Away f →+* (kbar ⊗[k] Localization.Away f) ⊗[kbar] Ω :=
    baseChangeHom (k := kbar) (A := kbar ⊗[k] Localization.Away f) Ω
  have hωδ : δ.toRingHom.comp ωT = omegaDelta f kbar Ω := rfl
  have h1 : δ.symm.toRingHom.comp (inclA f Ω) = ωT.comp i :=
    RingHom.ext fun x => by
      rw [← omegaDelta_comp_incl f kbar Ω]
      exact δ.symm_apply_apply _
  let s1 : PtsAt J (ωT.comp i) := PtsAt.map J δ.symm.toRingHom h1 s
  let s' : PtsAt (Jbar kbar J) ωT := pullLift i J ωT rfl s1
  obtain ⟨a, g, hs'⟩ := sections_eq_trace_add (k := kbar) (A := kbar ⊗[k] Localization.Away f)
    Ω (Jbar kbar J) B τ hτ s'
  have hinc := omegaDelta_comp_incl f kbar Ω
  let F : PtsAt (Jbar kbar J) ωT → Sec f J Ω := fun y =>
    pullProj i J (omegaDelta f kbar Ω) hinc (PtsAt.map (Jbar kbar J) δ.toRingHom hωδ y)
  have Fmul : ∀ y z, F (y * z) = F y * F z := by
    intro y z
    simp only [F, map_mul, pullProj_mul]
  have hFs : F s' = s := by
    have hρ : δ.toRingHom.comp (ωT.comp i) = inclA f Ω := by
      rw [← hinc, ← hωδ]; rfl
    have e1 := pullProj_map i J ωT rfl δ.toRingHom (omegaDelta f kbar Ω) hωδ (inclA f Ω) hinc hρ s'
    refine e1.trans ?_
    rw [show pullProj i J ωT rfl s' = s1 from pullProj_pullLift i J ωT rfl s1]
    show PtsAt.map J δ.toRingHom hρ (PtsAt.map J δ.symm.toRingHom h1 s) = s
    rw [PtsAt.map_map]
    have hid : δ.toRingHom.comp δ.symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun x => δ.apply_symm_apply x
    rw [PtsAt.map_congr J hid _ (RingHom.id_comp _) s]
    exact PtsAt.map_id J s
  obtain ⟨e', hnat, hτ'⟩ := hc
  let a0 : PtsAt B ι.toRingHom := a
  let x : PtsAt Tr.B (ι.comp ι₀).toRingHom := (e' ι.toRingHom).symm a0
  have hhh : ((algebraMap Ω (Ω ⊗[k] Localization.Away f)).comp ι.toRingHom).comp
      (algebraMap k kbar) = (inclA f Ω).comp (algebraMap k (Localization.Away f)) := by
    ext x
    simp [inclA, Algebra.TensorProduct.algebraMap_apply]
  have hT : F (traceAt (k := kbar) (A := kbar ⊗[k] Localization.Away f) B (Jbar kbar J) τ a) =
      Tr.τSec Ω (ι.comp ι₀).toRingHom (ι.comp ι₀).comp_algebraMap x := by
    have e1 := pullProj_map_traceAt f kbar Ω J B τ a
    refine e1.trans ?_
    have h3 := hτ' ((algebraMap Ω (Ω ⊗[k] Localization.Away f)).comp ι.toRingHom) (inclA f Ω) hhh
      (PtsAt.map Tr.B (algebraMap Ω (Ω ⊗[k] Localization.Away f))
        (RingHom.comp_assoc ι₀.toRingHom ι.toRingHom _).symm x)
    rw [hnat ι.toRingHom (algebraMap Ω (Ω ⊗[k] Localization.Away f)) x] at h3
    rw [MulEquiv.apply_symm_apply] at h3
    exact h3
  let g' : Sec f J kbar := pullProj i J (RingHom.id _) (RingHom.id_comp i)
    (PtsAt.ofSection (Jbar kbar J) (RingHom.id _) g)
  have hι : IsScalarTower.toAlgHom k kbar Ω = ι := AlgHom.ext fun _ => rfl
  have hG : F (PtsAt.ofSection (Jbar kbar J) ωT g) = SecMap f J ι g' := by
    have e1 := pullProj_map i J (RingHom.id _) (RingHom.id_comp i) (omegaDelta f kbar Ω)
      (omegaDelta f kbar Ω) (RingHom.comp_id _) (inclA f Ω) hinc hinc
      (PtsAt.ofSection (Jbar kbar J) (RingHom.id _) g)
    have e2 : SecMap f J ι g' = PtsAt.map J (omegaDelta f kbar Ω) hinc g' := by
      refine PtsAt.map_congr J ?_ _ _ g'
      rw [omegaDelta_eq_mapT, hι]
    rw [e2]
    refine Eq.trans ?_ e1
    show pullProj i J (omegaDelta f kbar Ω) hinc (PtsAt.map _ δ.toRingHom hωδ _) = _
    rw [PtsAt.map_ofSection, PtsAt.map_ofSection]
  refine ⟨x, g', ?_⟩
  rw [← hFs, hs', Fmul, hT, hG]

end KLOS.Descent

end
