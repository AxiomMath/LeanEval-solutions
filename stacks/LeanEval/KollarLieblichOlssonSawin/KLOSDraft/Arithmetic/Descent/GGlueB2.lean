module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceEval
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueB2Deg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.TensorFields

set_option maxSynthPendingDepth 3

/-!
# G3-B2: families of line bundles on `T_K ×_K V` (test rings `Rr`), generalised base `Ab`

Only the family-level part of the original `GlueB2.lean` (`famMap`, `sliceAt`, `famMap_mem_famDegZero`);
the representability statements (`RelJacobianRep`, `exists_picMorphism`) are not needed by the glue.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec.G.R2
open KLOS.Neron.Spec (PtsAt VanishesAt Sections picDegZero EssFT)

open KLOS.Descent.Lnt (GSetting)
open KLOS.Neron.Spec.G

universe u

namespace KLOS.Descent.G

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]


section B2

variable {π : T ⟶ U} (c : Chart (j ≫ cb) Ab)

/-- The map `T_S ⟶ T_K` for a ring `S` over `A₀` and over `K`, compatibly over `k`. -/
def toBaseChange (K : Type u) [Field K] [Algebra k K] {S : Type u} [CommRing S]
    (ψ : Ab →+* S) (θ : K →+* S)
    (hθ : θ.comp (algebraMap k K) = ψ.comp (algebraMap k (Ab))) :
    relFibre c π ψ ⟶ baseChangeK (j ≫ cb) π K :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom θ)) (by
    have e : c.ι ≫ j ≫ cb = Spec.map (CommRingCat.ofHom (algebraMap k (Ab))) := c.comp
    rw [← Category.assoc, pullback.condition]
    simp only [Category.assoc]
    rw [e]
    have key : CommRingCat.ofHom (algebraMap k (Ab)) ≫ CommRingCat.ofHom ψ =
        CommRingCat.ofHom (algebraMap k K) ≫ CommRingCat.ofHom θ :=
      CommRingCat.hom_ext (RingHom.ext fun x => (RingHom.congr_fun hθ x).symm)
    simp only [specExt, ← Spec.map_comp, key])

/-- `Ab → Ā = K ⊗_k Ab`. -/
abbrev incA (K : Type u) [Field K] [Algebra k K] : Ab →+* K ⊗[k] Ab :=
  (Algebra.TensorProduct.includeRight : Ab →ₐ[k] K ⊗[k] Ab).toRingHom

theorem incA_compat (K : Type u) [Field K] [Algebra k K] :
    (algebraMap K (K ⊗[k] Ab)).comp (algebraMap k K) =
      (incA (k := k) (Ab := Ab) K).comp (algebraMap k (Ab)) := by
  ext x
  simp [incA, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one]

/-- `T_K ×_K V` for `V = Spec Rr`. -/
abbrev famScheme (K : Type u) [Field K] [Algebra k K] (Rr : Type u) [CommRing Rr] [Algebra K Rr]
    (π : T ⟶ U) : Scheme.{u} :=
  pullback (pullback.snd _ _ : baseChangeK (j ≫ cb) π K ⟶ Spec (CommRingCat.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K Rr)))

/-- The slice `T_K ⟶ T_K ×_K V` at a `K`-point `ρ` of `V`. -/
def sliceAt (K : Type u) [Field K] [Algebra k K] (Rr : Type u) [CommRing Rr] [Algebra K Rr]
    (π : T ⟶ U) (ρ : Rr →ₐ[K] K) :
    baseChangeK (j ≫ cb) π K ⟶ famScheme (j := j) (cb := cb) K Rr π :=
  pullback.lift (𝟙 _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom)) (by
    rw [Category.id_comp, Category.assoc]
    have key : CommRingCat.ofHom (algebraMap K Rr) ≫ CommRingCat.ofHom ρ.toRingHom = 𝟙 _ :=
      CommRingCat.hom_ext (RingHom.ext fun x => by simp)
    rw [← Spec.map_comp, key, Spec.map_id, Category.comp_id])


section Proof

variable (K : Type u) [Field K] [Algebra k K] (Rr : Type u) [CommRing Rr] [Algebra K Rr]

/-- the test ring `S = Ā ⊗_K Rr` -/
abbrev testRing : Type u := (K ⊗[k] Ab) ⊗[K] Rr

/-- `A₀ → S`. -/
abbrev psiS : Ab →+* testRing (k := k) (Ab := Ab) K Rr :=
  (algebraMap (K ⊗[k] Ab) (testRing (k := k) (Ab := Ab) K Rr)).comp (incA (k := k) (Ab := Ab) K)

/-- the projection `ρ_S : Ā ⊗_K Rr → Ā` at a `K`-point `ρ` of `V`. -/
def rhoS (ρ : Rr →ₐ[K] K) : testRing (k := k) (Ab := Ab) K Rr →ₐ[K] (K ⊗[k] Ab) :=
  Algebra.TensorProduct.lift (AlgHom.id K _) ((Algebra.ofId K _).comp ρ)
    (fun _ _ => Commute.all _ _)

theorem rhoS_comp_psiS (ρ : Rr →ₐ[K] K) :
    (rhoS (k := k) (Ab := Ab) K Rr ρ).toRingHom.comp (psiS (k := k) (Ab := Ab) K Rr) = incA (k := k) (Ab := Ab) K := by
  ext x
  simp [rhoS, psiS, incA]

theorem rhoS_algebraMap (ρ : Rr →ₐ[K] K) (a : K ⊗[k] Ab) :
    rhoS (k := k) (Ab := Ab) K Rr ρ (algebraMap (K ⊗[k] Ab) (testRing (k := k) (Ab := Ab) K Rr) a) =
      a := by
  have : algebraMap (K ⊗[k] Ab) (testRing (k := k) (Ab := Ab) K Rr) a =
      a ⊗ₜ[K] (1 : Rr) := rfl
  rw [this]
  simp only [rhoS, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply, map_one,
    mul_one]

theorem rhoS_includeRight (ρ : Rr →ₐ[K] K) (r : Rr) :
    rhoS (k := k) (Ab := Ab) K Rr ρ (Algebra.TensorProduct.includeRight r) = algebraMap K _ (ρ r) := by
  simp [rhoS]

theorem psiS_compat :
    (algebraMap K (testRing (k := k) (Ab := Ab) K Rr)).comp (algebraMap k K) =
      (psiS (k := k) (Ab := Ab) K Rr).comp (algebraMap k (Ab)) := by
  rw [IsScalarTower.algebraMap_eq K (K ⊗[k] Ab) (testRing (k := k) (Ab := Ab) K Rr),
    RingHom.comp_assoc, incA_compat (k := k) (Ab := Ab) K, ← RingHom.comp_assoc]

/-- the class `𝓛` pulled back to `T_S`. -/
def famMap :
    relFibre c π (psiS (k := k) (Ab := Ab) K Rr) ⟶ famScheme (j := j) (cb := cb) K Rr π :=
  pullback.lift (toBaseChange (π := π) c K (psiS (k := k) (Ab := Ab) K Rr) (algebraMap K _) (psiS_compat (k := k) (Ab := Ab) K Rr))
    (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : Rr →ₐ[K] testRing (k := k) (Ab := Ab) K Rr).toRingHom)) (by
    have : toBaseChange (π := π) c K (psiS (k := k) (Ab := Ab) K Rr) (algebraMap K _) (psiS_compat (k := k) (Ab := Ab) K Rr) ≫
        pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K _)) := by
      exact pullback.lift_snd _ _ _
    rw [this, Category.assoc, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun x =>
      ((Algebra.TensorProduct.includeRight (R := K) (A := K ⊗[k] Ab)
        (B := Rr)).commutes x).symm))

@[reassoc (attr := simp)] theorem fibreMap'_fst {S S' : Type u} [CommRing S] [CommRing S']
    (ψ : Ab →+* S) (θ : S →+* S') (ψ' : Ab →+* S')
    (h : θ.comp ψ = ψ') :
    fibreMap' c π ψ θ ψ' h ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem fibreMap'_snd {S S' : Type u} [CommRing S] [CommRing S']
    (ψ : Ab →+* S) (θ : S →+* S') (ψ' : Ab →+* S')
    (h : θ.comp ψ = ψ') :
    fibreMap' c π ψ θ ψ' h ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom θ) := pullback.lift_snd _ _ _

@[reassoc (attr := simp)] theorem toBaseChange_fst (K : Type u) [Field K] [Algebra k K]
    {S : Type u} [CommRing S] (ψ : Ab →+* S) (θ : K →+* S)
    (hθ : θ.comp (algebraMap k K) = ψ.comp (algebraMap k (Ab))) :
    toBaseChange (π := π) c K ψ θ hθ ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem toBaseChange_snd (K : Type u) [Field K] [Algebra k K]
    {S : Type u} [CommRing S] (ψ : Ab →+* S) (θ : K →+* S)
    (hθ : θ.comp (algebraMap k K) = ψ.comp (algebraMap k (Ab))) :
    toBaseChange (π := π) c K ψ θ hθ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom θ) :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)] theorem famMap_fst :
    famMap (π := π) c K Rr ≫ pullback.fst _ _ =
      toBaseChange (π := π) c K (psiS (k := k) (Ab := Ab) K Rr) (algebraMap K _) (psiS_compat (k := k) (Ab := Ab) K Rr) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem famMap_snd :
    famMap (π := π) c K Rr ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : Rr →ₐ[K] testRing (k := k) (Ab := Ab) K Rr).toRingHom) :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)] theorem sliceAt_fst (ρ : Rr →ₐ[K] K) :
    sliceAt (j := j) (cb := cb) K Rr π ρ ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem sliceAt_snd (ρ : Rr →ₐ[K] K) :
    sliceAt (j := j) (cb := cb) K Rr π ρ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom) := pullback.lift_snd _ _ _

theorem fibreMap'_famMap (ρ : Rr →ₐ[K] K) :
    fibreMap' c π (psiS (k := k) (Ab := Ab) K Rr) (rhoS (k := k) (Ab := Ab) K Rr ρ).toRingHom (incA (k := k) (Ab := Ab) K)
        (rhoS_comp_psiS (k := k) (Ab := Ab) K Rr ρ) ≫ famMap (π := π) c K Rr =
      toBaseChange (π := π) c K (incA (k := k) (Ab := Ab) K) (algebraMap K _) (incA_compat (k := k) (Ab := Ab) K) ≫ sliceAt K Rr π ρ := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, famMap_fst, toBaseChange_fst, fibreMap'_fst, fibreMap'_fst_assoc,
        sliceAt_fst, Category.comp_id, famMap_fst_assoc, toBaseChange_fst_assoc]
    · simp only [Category.assoc, famMap_fst, toBaseChange_snd, fibreMap'_snd, fibreMap'_snd_assoc,
        sliceAt_fst, Category.comp_id, famMap_fst_assoc, toBaseChange_snd_assoc,
        toBaseChange_fst_assoc]
      rw [← Spec.map_comp]
      congr 2
      exact CommRingCat.hom_ext (RingHom.ext fun x => (rhoS (k := k) (Ab := Ab) K Rr ρ).commutes x)
  · simp only [Category.assoc, famMap_snd, toBaseChange_snd, fibreMap'_snd, fibreMap'_snd_assoc,
      sliceAt_snd, famMap_snd_assoc, toBaseChange_snd_assoc, sliceAt_snd_assoc]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun x => by simp [rhoS])

theorem class_compat (𝓛 : (famScheme (j := j) (cb := cb) K Rr π).picardGroup) (ρ : Rr →ₐ[K] K) :
    pullbackPicardHom (toBaseChange (π := π) c K (incA (k := k) (Ab := Ab) K) (algebraMap K _) (incA_compat (k := k) (Ab := Ab) K))
        (pullbackPicardHom (sliceAt K Rr π ρ) 𝓛) =
      pullbackPicardHom (fibreMap' c π (psiS (k := k) (Ab := Ab) K Rr) (rhoS (k := k) (Ab := Ab) K Rr ρ).toRingHom
        (incA (k := k) (Ab := Ab) K) (rhoS_comp_psiS (k := k) (Ab := Ab) K Rr ρ)) (pullbackPicardHom (famMap (π := π) c K Rr) 𝓛) := by
  rw [← pullbackPicardHom_comp_apply, ← pullbackPicardHom_comp_apply, fibreMap'_famMap]

theorem isDomain_testRing [IsAlgClosed K] [IsDomain Rr] [IsDomain (K ⊗[k] Ab)] :
    IsDomain (testRing (k := k) (Ab := Ab) K Rr) := by
  classical
  haveI : IsDomain (Rr ⊗[K] FractionRing (K ⊗[k] Ab)) :=
    KLOS.Chow.N1.Calc.BaseChange.isDomain_tensor_of_isDomain K Rr _
  have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id K Rr)
      (IsScalarTower.toAlgHom K (K ⊗[k] Ab)
        (FractionRing (K ⊗[k] Ab)))) := by
    have : Function.Injective (IsScalarTower.toAlgHom K (K ⊗[k] Ab)
        (FractionRing (K ⊗[k] Ab))) :=
      IsFractionRing.injective _ _
    exact Module.Flat.lTensor_preserves_injective_linearMap
      (IsScalarTower.toAlgHom K (K ⊗[k] Ab)
        (FractionRing (K ⊗[k] Ab))).toLinearMap this
  exact Function.Injective.isDomain
    ((Algebra.TensorProduct.map (AlgHom.id K Rr)
      (IsScalarTower.toAlgHom K (K ⊗[k] Ab)
        (FractionRing (K ⊗[k] Ab)))).comp
      (Algebra.TensorProduct.comm K (K ⊗[k] Ab) Rr).toAlgHom).toRingHom
    (hinj.comp (Algebra.TensorProduct.comm K _ Rr).injective)

theorem fibreMap'_comp (ρ : Rr →ₐ[K] K) {L : Type u} [Field L]
    (a : (K ⊗[k] Ab) →+* L) (ψ' : Ab →+* L)
    (hψ' : a.comp (incA (k := k) (Ab := Ab) K) = ψ') :
    fibreMap' c π (psiS (k := k) (Ab := Ab) K Rr) (a.comp (rhoS (k := k) (Ab := Ab) K Rr ρ).toRingHom) ψ'
        ((RingHom.comp_assoc _ _ _).trans ((congrArg a.comp (rhoS_comp_psiS (k := k) (Ab := Ab) K Rr ρ)).trans hψ')) =
      fibreMap' c π (incA (k := k) (Ab := Ab) K) a ψ' hψ' ≫
        fibreMap' c π (psiS (k := k) (Ab := Ab) K Rr) (rhoS (k := k) (Ab := Ab) K Rr ρ).toRingHom (incA (k := k) (Ab := Ab) K)
          (rhoS_comp_psiS (k := k) (Ab := Ab) K Rr ρ) := by
  subst hψ'
  apply pullback.hom_ext
  · simp only [Category.assoc, fibreMap'_fst, fibreMap'_fst_assoc]
  · simp only [Category.assoc, fibreMap'_snd, fibreMap'_snd_assoc]
    rw [← Spec.map_comp]
    rfl

theorem class_chain (𝓛 : (famScheme (j := j) (cb := cb) K Rr π).picardGroup) (ρ : Rr →ₐ[K] K) {L : Type u}
    [Field L] (a : (K ⊗[k] Ab) →+* L) (ψ' : Ab →+* L)
    (hψ' : a.comp (incA (k := k) (Ab := Ab) K) = ψ') :
    pullbackPicardHom (fibreMap' c π (psiS (k := k) (Ab := Ab) K Rr) (a.comp (rhoS (k := k) (Ab := Ab) K Rr ρ).toRingHom)
        ψ' ((RingHom.comp_assoc _ _ _).trans ((congrArg a.comp (rhoS_comp_psiS (k := k) (Ab := Ab) K Rr ρ)).trans hψ')))
      (pullbackPicardHom (famMap (π := π) c K Rr) 𝓛) =
    pullbackPicardHom (fibreMap' c π (incA (k := k) (Ab := Ab) K) a ψ' hψ')
      (pullbackPicardHom (toBaseChange (π := π) c K (incA (k := k) (Ab := Ab) K) (algebraMap K _) (incA_compat (k := k) (Ab := Ab) K))
        (pullbackPicardHom (sliceAt K Rr π ρ) 𝓛)) := by
  rw [class_compat c K Rr 𝓛 ρ, ← pullbackPicardHom_comp_apply, ← pullbackPicardHom_comp_apply,
    fibreMap'_comp c K Rr ρ a ψ' hψ', Category.assoc]
  simp only [pullbackPicardHom_comp_apply]

/-- **Degree constancy**: a line bundle on `T_K ×_K V` whose slices at all `K`-points have degree
`0` over `Ū` has degree `0` on the fibre over every field point of `Ā ⊗_K Rr`. -/
theorem famMap_mem_famDegZero (h : GSetting k Cb U T cb j π) [IsAlgClosed K] [IsDomain Rr]
    [Algebra.FiniteType K Rr] [IsDomain (K ⊗[k] Ab)]
    (𝓛 : (famScheme (j := j) (cb := cb) K Rr π).picardGroup)
    (hdeg : ∀ ρ : Rr →ₐ[K] K,
      pullbackPicardHom (toBaseChange (π := π) c K (incA (k := k) (Ab := Ab) K) (algebraMap K _) (incA_compat (k := k) (Ab := Ab) K))
        (pullbackPicardHom (sliceAt K Rr π ρ) 𝓛) ∈ famDegZero c π (incA (k := k) (Ab := Ab) K)) :
    pullbackPicardHom (famMap (π := π) c K Rr) 𝓛 ∈ famDegZero c π (psiS (k := k) (Ab := Ab) K Rr) := by
  haveI := isDomain_testRing (k := k) (Ab := Ab) K Rr
  haveI : PreconnectedSpace (Spec (CommRingCat.of (testRing (k := k) (Ab := Ab) K Rr))) :=
    preconnected_spec_of_isDomain _
  obtain ⟨ρ₀⟩ := exists_algHom_of_finiteType K Rr
  let a : (K ⊗[k] Ab) →+* FractionRing (K ⊗[k] Ab) :=
    algebraMap _ _
  refine mem_famDegZero_of_connected h c (psiS (k := k) (Ab := Ab) K Rr) _
    (a.comp (rhoS (k := k) (Ab := Ab) K Rr ρ₀).toRingHom) (a.comp (incA (k := k) (Ab := Ab) K))
    ((RingHom.comp_assoc _ _ _).trans (congrArg a.comp (rhoS_comp_psiS (k := k) (Ab := Ab) K Rr ρ₀))) ?_
  rw [class_chain c K Rr 𝓛 ρ₀ a (a.comp (incA (k := k) (Ab := Ab) K)) rfl]
  have := hdeg ρ₀
  simp only [famDegZero, AddSubgroup.mem_iInf, AddSubgroup.mem_comap] at this
  exact this _ inferInstance a

end Proof

end B2

end KLOS.Descent.G

end
