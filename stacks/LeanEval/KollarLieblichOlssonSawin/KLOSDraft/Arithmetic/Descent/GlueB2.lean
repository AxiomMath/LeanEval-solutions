module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB2Deg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.TensorFields

set_option maxSynthPendingDepth 3

/-!
# G3-B2: `J` represents the relative Picard functor on test schemes `V × Ū`

See `blueprint/B-LNT-G3-B2.md`.  `RelJacobianRep R` is the ring-level universal property of
`R.J = Pic⁰_{T/A₀}`; `exists_picMorphism` (B2) turns a family of fibrewise degree-`0` line bundles
`𝓛` on `T_K ×_K V` into a morphism `ψ : V × Ū ⟶ J̄` with `ψ(ρ) = Φ_K(𝓛_ρ)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec KLOS.Neron.Spec.R2

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {f : k[X]}


/-- **The ring-level universal property of `R.J = Pic⁰_{T/A₀}`** (strengthening of `RelJacobian`;
(a1) of `RelPicR2` on all rings): natural Abel–Jacobi homomorphisms
`aj ψ : Pic⁰-fibrewise(T_S) → J(ψ)` for every ring map `ψ : A₀ → S`, extending `Φ` on global
classes. -/
structure RelJacobianRep {π : T ⟶ U} (h : Setting k U T j π) {f : k[X]} {c : Chart (j ≫ P1.toSpec k) f}
    (R : RelJacobian h c) where
  aj : ∀ {S : Type u} [CommRing S] (ψ : Localization.Away f →+* S),
    Multiplicative (famDegZero c π ψ) →* PtsAt R.J ψ
  natural : ∀ {S S' : Type u} [CommRing S] [CommRing S'] (ψ : Localization.Away f →+* S)
    (ρ : S →+* S') (x : famDegZero c π ψ)
    (hx : pullbackPicardHom (fibreMap c π ψ ρ) (x : _) ∈ famDegZero c π (ρ.comp ψ)),
    aj (ρ.comp ψ) (Multiplicative.ofAdd ⟨_, hx⟩) =
      PtsAt.map R.J ρ rfl (aj ψ (Multiplicative.ofAdd x))
  spec : ∀ {S : Type u} [CommRing S] (ψ : Localization.Away f →+* S) (x : degZero c π)
    (hx : pullbackPicardHom (pullback.fst _ _ : relFibre c π ψ ⟶ T) (x : T.picardGroup) ∈
      famDegZero c π ψ),
    aj ψ (Multiplicative.ofAdd ⟨_, hx⟩) = PtsAt.ofSection R.J ψ (R.Φ (Multiplicative.ofAdd x))

theorem RelJacobianRep.natural' {π : T ⟶ U} {h : Setting k U T j π} {c : Chart (j ≫ P1.toSpec k) f}
    {R : RelJacobian h c} (Rep : RelJacobianRep h R) {S S' : Type u} [CommRing S] [CommRing S']
    (ψ : Localization.Away f →+* S) (θ : S →+* S') (ψ' : Localization.Away f →+* S')
    (hψ : θ.comp ψ = ψ') (x : famDegZero c π ψ) (y : famDegZero c π ψ')
    (hy : (y : (relFibre c π ψ').picardGroup) =
      pullbackPicardHom (fibreMap' c π ψ θ ψ' hψ) (x : (relFibre c π ψ).picardGroup)) :
    Rep.aj ψ' (Multiplicative.ofAdd y) = PtsAt.map R.J θ hψ (Rep.aj ψ (Multiplicative.ofAdd x)) := by
  subst hψ
  have e : fibreMap' c π ψ θ (θ.comp ψ) rfl = fibreMap c π ψ θ := rfl
  rw [e] at hy
  have hy2 : (pullbackPicardHom (fibreMap c π ψ θ) (x : (relFibre c π ψ).picardGroup)) ∈
      famDegZero c π (θ.comp ψ) := by rw [← hy]; exact y.2
  have h2 := Rep.natural ψ θ x hy2
  have : y = ⟨_, hy2⟩ := Subtype.ext hy
  rw [this]
  exact h2

section B2

variable {π : T ⟶ U} (c : Chart (j ≫ P1.toSpec k) f)

/-- The map `T_S ⟶ T_K` for a ring `S` over `A₀` and over `K`, compatibly over `k`. -/
def toBaseChange (K : Type u) [Field K] [Algebra k K] {S : Type u} [CommRing S]
    (ψ : Localization.Away f →+* S) (θ : K →+* S)
    (hθ : θ.comp (algebraMap k K) = ψ.comp (algebraMap k (Localization.Away f))) :
    relFibre c π ψ ⟶ baseChangeK (j ≫ P1.toSpec k) π K :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom θ)) (by
    have e : c.ι ≫ j ≫ P1.toSpec k = Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away f))) := c.comp
    rw [← Category.assoc, pullback.condition]
    simp only [Category.assoc]
    rw [e]
    have key : CommRingCat.ofHom (algebraMap k (Localization.Away f)) ≫ CommRingCat.ofHom ψ =
        CommRingCat.ofHom (algebraMap k K) ≫ CommRingCat.ofHom θ :=
      CommRingCat.hom_ext (RingHom.ext fun x => (RingHom.congr_fun hθ x).symm)
    simp only [specExt, ← Spec.map_comp, key])

/-- `A₀ → Ā = K ⊗_k A₀`. -/
abbrev incA (K : Type u) [Field K] [Algebra k K] : Localization.Away f →+* K ⊗[k] Localization.Away f :=
  (Algebra.TensorProduct.includeRight : Localization.Away f →ₐ[k] K ⊗[k] Localization.Away f).toRingHom

theorem incA_compat (K : Type u) [Field K] [Algebra k K] :
    (algebraMap K (K ⊗[k] Localization.Away f)).comp (algebraMap k K) =
      (incA (f := f) K).comp (algebraMap k (Localization.Away f)) := by
  ext x
  simp [incA, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one]

/-- `T_K ×_K V` for `V = Spec Rr`. -/
abbrev famScheme (K : Type u) [Field K] [Algebra k K] (Rr : Type u) [CommRing Rr] [Algebra K Rr]
    (π : T ⟶ U) : Scheme.{u} :=
  pullback (pullback.snd _ _ : baseChangeK (j ≫ P1.toSpec k) π K ⟶ Spec (CommRingCat.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K Rr)))

/-- The slice `T_K ⟶ T_K ×_K V` at a `K`-point `ρ` of `V`. -/
def sliceAt (K : Type u) [Field K] [Algebra k K] (Rr : Type u) [CommRing Rr] [Algebra K Rr]
    (π : T ⟶ U) (ρ : Rr →ₐ[K] K) :
    baseChangeK (j ≫ P1.toSpec k) π K ⟶ famScheme (j := j) K Rr π :=
  pullback.lift (𝟙 _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom)) (by
    rw [Category.id_comp, Category.assoc]
    have key : CommRingCat.ofHom (algebraMap K Rr) ≫ CommRingCat.ofHom ρ.toRingHom = 𝟙 _ :=
      CommRingCat.hom_ext (RingHom.ext fun x => by simp)
    rw [← Spec.map_comp, key, Spec.map_id, Category.comp_id])

section PtsBar

variable (K : Type u) [Field K] [Algebra k K] (J : Over (Spec (CommRingCat.of (Localization.Away f))))
  [GrpObj J]

/-- `ptsPullback` for `J̄ = Jbar K J`. -/
def ptsBar {R : Type u} [CommRing R] (ψ : (K ⊗[k] Localization.Away f) →+* R) :
    PtsAt (Jbar K J) ψ ≃* PtsAt J (ψ.comp (incA (f := f) K)) :=
  ptsPullback (incA (f := f) K) J ψ

theorem ptsBar_map {R R' : Type u} [CommRing R] [CommRing R'] (ψ : (K ⊗[k] Localization.Away f) →+* R)
    (ψ' : (K ⊗[k] Localization.Away f) →+* R') (φ : R →+* R') (h : φ.comp ψ = ψ')
    (y : PtsAt (Jbar K J) ψ) :
    ptsBar K J ψ' (PtsAt.map _ φ h y) =
      PtsAt.map J φ (by rw [← RingHom.comp_assoc, h]) (ptsBar K J ψ y) :=
  ptsPullback_map (incA (f := f) K) J ψ ψ' φ h y

end PtsBar

section Proof

variable (K : Type u) [Field K] [Algebra k K] (Rr : Type u) [CommRing Rr] [Algebra K Rr]

/-- the test ring `S = Ā ⊗_K Rr` -/
abbrev testRing : Type u := (K ⊗[k] Localization.Away f) ⊗[K] Rr

/-- `A₀ → S`. -/
abbrev psiS : Localization.Away f →+* testRing (f := f) K Rr :=
  (algebraMap (K ⊗[k] Localization.Away f) (testRing (f := f) K Rr)).comp (incA K)

/-- the projection `ρ_S : Ā ⊗_K Rr → Ā` at a `K`-point `ρ` of `V`. -/
def rhoS (ρ : Rr →ₐ[K] K) : testRing (f := f) K Rr →ₐ[K] (K ⊗[k] Localization.Away f) :=
  Algebra.TensorProduct.lift (AlgHom.id K _) ((Algebra.ofId K _).comp ρ)
    (fun _ _ => Commute.all _ _)

theorem rhoS_comp_psiS (ρ : Rr →ₐ[K] K) :
    (rhoS (f := f) K Rr ρ).toRingHom.comp (psiS (f := f) K Rr) = incA K := by
  ext x
  simp [rhoS, psiS, incA]

theorem rhoS_algebraMap (ρ : Rr →ₐ[K] K) (a : K ⊗[k] Localization.Away f) :
    rhoS (f := f) K Rr ρ (algebraMap (K ⊗[k] Localization.Away f) (testRing (f := f) K Rr) a) =
      a := by
  have : algebraMap (K ⊗[k] Localization.Away f) (testRing (f := f) K Rr) a =
      a ⊗ₜ[K] (1 : Rr) := rfl
  rw [this]
  simp only [rhoS, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply, map_one,
    mul_one]

theorem rhoS_includeRight (ρ : Rr →ₐ[K] K) (r : Rr) :
    rhoS (f := f) K Rr ρ (Algebra.TensorProduct.includeRight r) = algebraMap K _ (ρ r) := by
  simp [rhoS]

theorem psiS_compat :
    (algebraMap K (testRing (f := f) K Rr)).comp (algebraMap k K) =
      (psiS (f := f) K Rr).comp (algebraMap k (Localization.Away f)) := by
  rw [IsScalarTower.algebraMap_eq K (K ⊗[k] Localization.Away f) (testRing (f := f) K Rr),
    RingHom.comp_assoc, incA_compat K, ← RingHom.comp_assoc]

/-- the class `𝓛` pulled back to `T_S`. -/
def famMap :
    relFibre c π (psiS (f := f) K Rr) ⟶ famScheme (j := j) K Rr π :=
  pullback.lift (toBaseChange (π := π) c K (psiS (f := f) K Rr) (algebraMap K _) (psiS_compat K Rr))
    (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : Rr →ₐ[K] testRing (f := f) K Rr).toRingHom)) (by
    have : toBaseChange (π := π) c K (psiS (f := f) K Rr) (algebraMap K _) (psiS_compat K Rr) ≫
        pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K _)) := by
      exact pullback.lift_snd _ _ _
    rw [this, Category.assoc, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun x =>
      ((Algebra.TensorProduct.includeRight (R := K) (A := K ⊗[k] Localization.Away f)
        (B := Rr)).commutes x).symm))

@[reassoc (attr := simp)] theorem fibreMap'_fst {S S' : Type u} [CommRing S] [CommRing S']
    (ψ : Localization.Away f →+* S) (θ : S →+* S') (ψ' : Localization.Away f →+* S')
    (h : θ.comp ψ = ψ') :
    fibreMap' c π ψ θ ψ' h ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem fibreMap'_snd {S S' : Type u} [CommRing S] [CommRing S']
    (ψ : Localization.Away f →+* S) (θ : S →+* S') (ψ' : Localization.Away f →+* S')
    (h : θ.comp ψ = ψ') :
    fibreMap' c π ψ θ ψ' h ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom θ) := pullback.lift_snd _ _ _

@[reassoc (attr := simp)] theorem toBaseChange_fst (K : Type u) [Field K] [Algebra k K]
    {S : Type u} [CommRing S] (ψ : Localization.Away f →+* S) (θ : K →+* S)
    (hθ : θ.comp (algebraMap k K) = ψ.comp (algebraMap k (Localization.Away f))) :
    toBaseChange (π := π) c K ψ θ hθ ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem toBaseChange_snd (K : Type u) [Field K] [Algebra k K]
    {S : Type u} [CommRing S] (ψ : Localization.Away f →+* S) (θ : K →+* S)
    (hθ : θ.comp (algebraMap k K) = ψ.comp (algebraMap k (Localization.Away f))) :
    toBaseChange (π := π) c K ψ θ hθ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom θ) :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)] theorem famMap_fst :
    famMap (π := π) c K Rr ≫ pullback.fst _ _ =
      toBaseChange (π := π) c K (psiS (f := f) K Rr) (algebraMap K _) (psiS_compat K Rr) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem famMap_snd :
    famMap (π := π) c K Rr ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : Rr →ₐ[K] testRing (f := f) K Rr).toRingHom) :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)] theorem sliceAt_fst (ρ : Rr →ₐ[K] K) :
    sliceAt (j := j) K Rr π ρ ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem sliceAt_snd (ρ : Rr →ₐ[K] K) :
    sliceAt (j := j) K Rr π ρ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom) := pullback.lift_snd _ _ _

theorem fibreMap'_famMap (ρ : Rr →ₐ[K] K) :
    fibreMap' c π (psiS (f := f) K Rr) (rhoS (f := f) K Rr ρ).toRingHom (incA K)
        (rhoS_comp_psiS K Rr ρ) ≫ famMap (π := π) c K Rr =
      toBaseChange (π := π) c K (incA K) (algebraMap K _) (incA_compat K) ≫ sliceAt K Rr π ρ := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, famMap_fst, toBaseChange_fst, fibreMap'_fst, fibreMap'_fst_assoc,
        sliceAt_fst, Category.comp_id, famMap_fst_assoc, toBaseChange_fst_assoc]
    · simp only [Category.assoc, famMap_fst, toBaseChange_snd, fibreMap'_snd, fibreMap'_snd_assoc,
        sliceAt_fst, Category.comp_id, famMap_fst_assoc, toBaseChange_snd_assoc,
        toBaseChange_fst_assoc]
      rw [← Spec.map_comp]
      congr 2
      exact CommRingCat.hom_ext (RingHom.ext fun x => (rhoS (f := f) K Rr ρ).commutes x)
  · simp only [Category.assoc, famMap_snd, toBaseChange_snd, fibreMap'_snd, fibreMap'_snd_assoc,
      sliceAt_snd, famMap_snd_assoc, toBaseChange_snd_assoc, sliceAt_snd_assoc]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun x => by simp [rhoS])

theorem class_compat (𝓛 : (famScheme (j := j) K Rr π).picardGroup) (ρ : Rr →ₐ[K] K) :
    pullbackPicardHom (toBaseChange (π := π) c K (incA K) (algebraMap K _) (incA_compat K))
        (pullbackPicardHom (sliceAt K Rr π ρ) 𝓛) =
      pullbackPicardHom (fibreMap' c π (psiS (f := f) K Rr) (rhoS (f := f) K Rr ρ).toRingHom
        (incA K) (rhoS_comp_psiS K Rr ρ)) (pullbackPicardHom (famMap (π := π) c K Rr) 𝓛) := by
  rw [← pullbackPicardHom_comp_apply, ← pullbackPicardHom_comp_apply, fibreMap'_famMap]

theorem isDomain_testRing [IsAlgClosed K] [IsDomain Rr] [IsDomain (K ⊗[k] Localization.Away f)] :
    IsDomain (testRing (f := f) K Rr) := by
  classical
  haveI : IsDomain (Rr ⊗[K] FractionRing (K ⊗[k] Localization.Away f)) :=
    KLOS.Chow.N1.Calc.BaseChange.isDomain_tensor_of_isDomain K Rr _
  have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id K Rr)
      (IsScalarTower.toAlgHom K (K ⊗[k] Localization.Away f)
        (FractionRing (K ⊗[k] Localization.Away f)))) := by
    have : Function.Injective (IsScalarTower.toAlgHom K (K ⊗[k] Localization.Away f)
        (FractionRing (K ⊗[k] Localization.Away f))) :=
      IsFractionRing.injective _ _
    exact Module.Flat.lTensor_preserves_injective_linearMap
      (IsScalarTower.toAlgHom K (K ⊗[k] Localization.Away f)
        (FractionRing (K ⊗[k] Localization.Away f))).toLinearMap this
  exact Function.Injective.isDomain
    ((Algebra.TensorProduct.map (AlgHom.id K Rr)
      (IsScalarTower.toAlgHom K (K ⊗[k] Localization.Away f)
        (FractionRing (K ⊗[k] Localization.Away f)))).comp
      (Algebra.TensorProduct.comm K (K ⊗[k] Localization.Away f) Rr).toAlgHom).toRingHom
    (hinj.comp (Algebra.TensorProduct.comm K _ Rr).injective)

theorem fibreMap'_comp (ρ : Rr →ₐ[K] K) {L : Type u} [Field L]
    (a : (K ⊗[k] Localization.Away f) →+* L) (ψ' : Localization.Away f →+* L)
    (hψ' : a.comp (incA K) = ψ') :
    fibreMap' c π (psiS (f := f) K Rr) (a.comp (rhoS (f := f) K Rr ρ).toRingHom) ψ'
        ((RingHom.comp_assoc _ _ _).trans ((congrArg a.comp (rhoS_comp_psiS K Rr ρ)).trans hψ')) =
      fibreMap' c π (incA K) a ψ' hψ' ≫
        fibreMap' c π (psiS (f := f) K Rr) (rhoS (f := f) K Rr ρ).toRingHom (incA K)
          (rhoS_comp_psiS K Rr ρ) := by
  subst hψ'
  apply pullback.hom_ext
  · simp only [Category.assoc, fibreMap'_fst, fibreMap'_fst_assoc]
  · simp only [Category.assoc, fibreMap'_snd, fibreMap'_snd_assoc]
    rw [← Spec.map_comp]
    rfl

theorem class_chain (𝓛 : (famScheme (j := j) K Rr π).picardGroup) (ρ : Rr →ₐ[K] K) {L : Type u}
    [Field L] (a : (K ⊗[k] Localization.Away f) →+* L) (ψ' : Localization.Away f →+* L)
    (hψ' : a.comp (incA K) = ψ') :
    pullbackPicardHom (fibreMap' c π (psiS (f := f) K Rr) (a.comp (rhoS (f := f) K Rr ρ).toRingHom)
        ψ' ((RingHom.comp_assoc _ _ _).trans ((congrArg a.comp (rhoS_comp_psiS K Rr ρ)).trans hψ')))
      (pullbackPicardHom (famMap (π := π) c K Rr) 𝓛) =
    pullbackPicardHom (fibreMap' c π (incA K) a ψ' hψ')
      (pullbackPicardHom (toBaseChange (π := π) c K (incA K) (algebraMap K _) (incA_compat K))
        (pullbackPicardHom (sliceAt K Rr π ρ) 𝓛)) := by
  refine (congrArg (fun φ => pullbackPicardHom φ (pullbackPicardHom (famMap (π := π) c K Rr) 𝓛))
    (fibreMap'_comp c K Rr ρ a ψ' hψ')).trans ?_
  refine (pullbackPicardHom_comp_apply _ _ _).trans ?_
  exact congrArg (pullbackPicardHom (fibreMap' c π (incA K) a ψ' hψ'))
    (class_compat c K Rr 𝓛 ρ).symm

/-- **Degree constancy**: a line bundle on `T_K ×_K V` whose slices at all `K`-points have degree
`0` over `Ū` has degree `0` on the fibre over every field point of `Ā ⊗_K Rr`. -/
theorem famMap_mem_famDegZero (h : Setting k U T j π) [IsAlgClosed K] [IsDomain Rr]
    [Algebra.FiniteType K Rr] [IsDomain (K ⊗[k] Localization.Away f)]
    (𝓛 : (famScheme (j := j) K Rr π).picardGroup)
    (hdeg : ∀ ρ : Rr →ₐ[K] K,
      pullbackPicardHom (toBaseChange (π := π) c K (incA K) (algebraMap K _) (incA_compat K))
        (pullbackPicardHom (sliceAt K Rr π ρ) 𝓛) ∈ famDegZero c π (incA (f := f) K)) :
    pullbackPicardHom (famMap (π := π) c K Rr) 𝓛 ∈ famDegZero c π (psiS (f := f) K Rr) := by
  haveI := isDomain_testRing (f := f) K Rr
  haveI : PreconnectedSpace (Spec (CommRingCat.of (testRing (f := f) K Rr))) :=
    preconnected_spec_of_isDomain _
  obtain ⟨ρ₀⟩ := exists_algHom_of_finiteType K Rr
  let a : (K ⊗[k] Localization.Away f) →+* FractionRing (K ⊗[k] Localization.Away f) :=
    algebraMap _ _
  refine mem_famDegZero_of_connected h c (psiS (f := f) K Rr) _
    (a.comp (rhoS (f := f) K Rr ρ₀).toRingHom) (a.comp (incA K))
    ((RingHom.comp_assoc _ _ _).trans (congrArg a.comp (rhoS_comp_psiS K Rr ρ₀))) ?_
  rw [class_chain c K Rr 𝓛 ρ₀ a (a.comp (incA K)) rfl]
  have := hdeg ρ₀
  simp only [famDegZero, AddSubgroup.mem_iInf, AddSubgroup.mem_comap] at this
  exact this _ inferInstance a

end Proof

/-- **B2.** `J` represents the relative Picard functor on the test schemes `V × Ū`: a line bundle
`𝓛` on `T_K ×_K V` whose slices `𝓛_ρ` (`ρ ∈ V(K)`) have fibre degree `0` over `Ū` defines a morphism
`ψ : V × Ū ⟶ J̄` over `Ū` with `ψ(ρ) = Φ_K(𝓛_ρ)`, where `Φ_K = aj_Ā ∘ (restriction to T_Ā)`. -/
theorem exists_picMorphism [CharZero k] (h : Setting k U T j π) {R : RelJacobian h c}
    (Rep : RelJacobianRep h R) (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    (Rr : Type u) [CommRing Rr] [Algebra K Rr] [IsDomain Rr] [Algebra.FiniteType K Rr]
    [IsDomain (K ⊗[k] Localization.Away f)]
    (𝓛 : (famScheme (j := j) K Rr π).picardGroup)
    (hdeg : ∀ ρ : Rr →ₐ[K] K,
      pullbackPicardHom (toBaseChange c K (incA K) (algebraMap K _) (incA_compat K))
        (pullbackPicardHom (sliceAt K Rr π ρ) 𝓛) ∈ famDegZero c π (incA (f := f) K)) :
    ∃ ψ : (baseChangeFun K (K ⊗[k] Localization.Away f)).obj (Over.mk (specStruct K Rr)) ⟶
        Jbar K R.J,
      ∀ ρ : Rr →ₐ[K] K,
        evalAt (A' := K ⊗[k] Localization.Away f) ψ
          (constPtsMap (Algebra.ofId K (K ⊗[k] Localization.Away f))
            (constPtsMap ρ (𝟙 (Over.mk (specStruct K Rr))))) =
        (ptsBar K R.J (algebraMap _ (K ⊗[k] Localization.Away f))).symm
          (Rep.aj (incA K) (Multiplicative.ofAdd ⟨_, hdeg ρ⟩)) := by
  classical
  have hx := famMap_mem_famDegZero (π := π) c K Rr h 𝓛 hdeg
  let x : famDegZero c π (psiS (f := f) K Rr) := ⟨_, hx⟩
  let s' : PtsAt (Jbar K R.J) (algebraMap (K ⊗[k] Localization.Away f)
      (testRing (f := f) K Rr)) :=
    (ptsBar K R.J (algebraMap _ (testRing (f := f) K Rr))).symm
      (Rep.aj (psiS (f := f) K Rr) (Multiplicative.ofAdd x))
  obtain ⟨ψ, hψ⟩ := exists_evalAt_eq (k := K) (A := K ⊗[k] Localization.Away f) Rr s'
  refine ⟨ψ, fun ρ => ?_⟩
  have hρ : (rhoS (f := f) K Rr ρ).toRingHom.comp
      (algebraMap (K ⊗[k] Localization.Away f) (testRing (f := f) K Rr)) =
        algebraMap (K ⊗[k] Localization.Away f) (K ⊗[k] Localization.Away f) :=
    RingHom.ext fun a => rhoS_algebraMap K Rr ρ a
  have e1 := evalAt_natural (rhoS (f := f) K Rr ρ) hρ ψ
    (constPtsMap (Algebra.TensorProduct.includeRight (R := K) (A := K ⊗[k] Localization.Away f)
      (B := Rr)) (𝟙 (Over.mk (specStruct K Rr))))
  have e2 : (rhoS (f := f) K Rr ρ).comp (Algebra.TensorProduct.includeRight (R := K)
      (A := K ⊗[k] Localization.Away f) (B := Rr)) = (Algebra.ofId K _).comp ρ := by
    ext r; simp [rhoS]
  have e3 : constPtsMap (Algebra.ofId K (K ⊗[k] Localization.Away f))
      (constPtsMap ρ (𝟙 (Over.mk (specStruct K Rr)))) =
      constPtsMap ((rhoS (f := f) K Rr ρ).comp (Algebra.TensorProduct.includeRight (R := K)
        (A := K ⊗[k] Localization.Away f) (B := Rr))) (𝟙 (Over.mk (specStruct K Rr))) := by
    rw [e2, constPtsMap_comp]
  have e1' : PtsAt.map (Jbar K R.J) (rhoS (f := f) K Rr ρ).toRingHom hρ s' =
      evalAt (A' := K ⊗[k] Localization.Away f) ψ
        (constPtsMap (Algebra.ofId K (K ⊗[k] Localization.Away f))
          (constPtsMap ρ (𝟙 (Over.mk (specStruct K Rr))))) :=
    (congrArg (PtsAt.map (Jbar K R.J) (rhoS (f := f) K Rr ρ).toRingHom hρ) hψ.symm).trans
      (e1.trans (congrArg (evalAt (A' := K ⊗[k] Localization.Away f) ψ)
        ((constPtsMap_comp _ _ _).trans e3.symm)))
  refine e1'.symm.trans ?_
  rw [MulEquiv.eq_symm_apply]
  have e4 := ptsBar_map K R.J _ _ (rhoS (f := f) K Rr ρ).toRingHom hρ s'
  refine e4.trans ?_
  have e5 : ptsBar K R.J (algebraMap (K ⊗[k] Localization.Away f) (testRing (f := f) K Rr)) s' =
      Rep.aj (psiS (f := f) K Rr) (Multiplicative.ofAdd x) := MulEquiv.apply_symm_apply _ _
  rw [e5]
  exact (Rep.natural' (psiS (f := f) K Rr) (rhoS (f := f) K Rr ρ).toRingHom (incA K)
    (rhoS_comp_psiS K Rr ρ) x ⟨_, hdeg ρ⟩ (class_compat c K Rr 𝓛 ρ)).symm

end B2

end KLOS.Descent

end
