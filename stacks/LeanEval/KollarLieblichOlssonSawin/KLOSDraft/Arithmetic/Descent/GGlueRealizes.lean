module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueCFinal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueB2fg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GRelJacobianK
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4Line

set_option maxSynthPendingDepth 3

/-!
# `Realizes` at `K = k` (generalised base): the stage lemmas and the final proof

Port of the parts of `GlueB4.lean` (`exists_picMorphism_of_pts`) and `GlueCRealizes.lean`
(`CanonFor`, `core_k1`, `realizes_of`) needed when the base field `K = k₁ = k` is algebraically
closed (no spreading out / descent from `K̄`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct Stacks.SheafOfModules KLOS.Neron
open KLOS.Neron.Spec (PtsAt VanishesAt Sections picDegZero EssFT essFT_algebraMap_fractionRing essFT_comp)

open KLOS.Descent.Lnt (GSetting)
open KLOS.Neron.Spec.G KLOS.Neron.Spec.G.R2
open KLOS.Descent.Glue

universe u

namespace KLOS.Descent.G.Glue

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {h : GSetting k Cb U T cb j π} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
  {c : Chart (j ≫ cb) Ab}

section PtsBar

variable (K : Type u) [Field K] [Algebra k K] (J : Over (Spec (CommRingCat.of Ab))) [GrpObj J]

/-- `ptsPullback` for `J̄ = Jbar (k := k) K J`. -/
def ptsBar {R : Type u} [CommRing R] (ψ : (K ⊗[k] Ab) →+* R) :
    PtsAt (Jbar (k := k) K J) ψ ≃* PtsAt J (ψ.comp (inclA (k := k) Ab K)) :=
  ptsPullback (inclA (k := k) Ab K) J ψ

theorem ptsBar_map {R R' : Type u} [CommRing R] [CommRing R'] (ψ : (K ⊗[k] Ab) →+* R)
    (ψ' : (K ⊗[k] Ab) →+* R') (φ : R →+* R') (h : φ.comp ψ = ψ')
    (y : PtsAt (Jbar (k := k) K J) ψ) :
    ptsBar K J ψ' (PtsAt.map _ φ h y) =
      PtsAt.map J φ (by rw [← RingHom.comp_assoc, h]) (ptsBar K J ψ y) :=
  ptsPullback_map (inclA (k := k) Ab K) J ψ ψ' φ h y

end PtsBar

section Translate

variable {K : Type u} [Field K] [Algebra k K] {J : Over (Spec (CommRingCat.of Ab))} [GrpObj J]

/-- Translation between the `ptsBar` and the `sectionsPullback` incarnations of `Φ(x)`. -/
theorem ptsToSections_eq_of_ptsBar (p : PtsAt J (incA (k := k) (Ab := Ab) K))
    (q : PtsAt (Jbar (k := k) K J) (algebraMap (K ⊗[k] Ab) (K ⊗[k] Ab)))
    (hq : q = (ptsBar K J (algebraMap (K ⊗[k] Ab) (K ⊗[k] Ab))).symm p) :
    ptsToSections q = (sectionsPullback (inclA (k := k) Ab K) J).symm p := by
  set y := (sectionsPullback (inclA (k := k) Ab K) J).symm p with hy
  have h1 : ptsBar K J (algebraMap (K ⊗[k] Ab) (K ⊗[k] Ab)) q = p := by
    rw [hq]; exact MulEquiv.apply_symm_apply _ _
  have h2 : ptsBar K J (algebraMap (K ⊗[k] Ab) (K ⊗[k] Ab))
      (PtsAt.ofSection _ (algebraMap (K ⊗[k] Ab) (K ⊗[k] Ab)) y) = p := by
    unfold ptsBar
    have key := ptsPullback_ofSection (ι := inclA (k := k) Ab K) (J := J)
      (algebraMap (K ⊗[k] Ab) (K ⊗[k] Ab)) y
    have : sectionsPullback (inclA (k := k) Ab K) J y = p := MulEquiv.apply_symm_apply _ _
    rw [this] at key
    refine key.trans ?_
    exact (PtsAt.map_congr (J := J) (rfl : algebraMap (K ⊗[k] Ab)
      (K ⊗[k] Ab) = RingHom.id _) _ (RingHom.id_comp _) p).trans
      (PtsAt.map_id (J := J) p)
  have h3 : q = PtsAt.ofSection _ (algebraMap (K ⊗[k] Ab) (K ⊗[k] Ab)) y :=
    (ptsBar K J (algebraMap (K ⊗[k] Ab) (K ⊗[k] Ab))).injective (h1.trans h2.symm)
  rw [h3]
  exact ptsToSections_ofSection (J := baseChangeOver (inclA (k := k) Ab K) J) y

end Translate

theorem mem_picDegZero_fibreMap' {S L : Type u} [CommRing S] [Field L] {c : Chart (j ≫ cb) Ab}
    (ψ : Ab →+* S) {x : (relFibre c π ψ).picardGroup} (hx : x ∈ famDegZero c π ψ)
    (θ : S →+* L) (ψ' : Ab →+* L) (hψ : θ.comp ψ = ψ') :
    pullbackPicardHom (fibreMap' c π ψ θ ψ' hψ) x ∈ picDegZero (relπ c π ψ') := by
  subst hψ
  exact mem_picDegZero_of_famDegZero' c π ψ hx θ

section Generic

theorem ptsAt_ext_generic {A' A : Type u} [CommRing A'] [CommRing A] [IsDomain A]
    {J : Over (Spec (CommRingCat.of A'))} [GrpObj J] [IsSeparated J.hom] (ψ : A' →+* A)
    (u v : PtsAt J ψ)
    (h : PtsAt.map J (algebraMap A (FractionRing A)) rfl u =
      PtsAt.map J (algebraMap A (FractionRing A)) rfl v) : u = v := by
  apply Over.OverMorphism.ext
  haveI : IsReduced (Over.mk (Spec.map (CommRingCat.ofHom ψ))).left :=
    (inferInstance : IsReduced (Spec (CommRingCat.of A)))
  have hu := Over.w u
  have hv := Over.w v
  haveI : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))) := by
    first | infer_instance | exact?
  refine ext_of_isDominant_of_isSeparated J.hom (hu.trans hv.symm)
    (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))) ?_
  have := congrArg (fun m => m.left) h
  simpa [PtsAt.map, KLOS.Neron.Spec.ptsHom] using this

end Generic

variable {J : Over (Spec (CommRingCat.of Ab))} [GrpObj J]

/-- **`D₁` is the canonical `Φ` of the `ModelAJ` `M`** (over a field `k₁ ⊆ K` finitely generated
over `k`): classes of `T_{k₁}` of fibre degree `0` over `Ū_{k₁}` are in `P0`, and `Φ_{k₁}` agrees
with `M.aj` at the generic point of `Ū_{k₁}`. -/
structure CanonFor [IsDomain (Ab)] (M : ModelAJ c π J) (k₁ : Type u) [Field k₁]
    [Algebra k k₁] [IsDomain (k₁ ⊗[k] Ab)] (D₁ : RelJacobianK h c J k₁) : Prop where
  degZero_mem : ∀ x : (baseChangeK (j ≫ cb) π k₁).picardGroup,
    pullbackPicardHom (toBaseChange (π := π) c k₁ (incA (k := k) (Ab := Ab) k₁) (algebraMap k₁ _)
      (incA_compat k₁)) x ∈ famDegZero c π (incA (k := k) (Ab := Ab) k₁) → x ∈ D₁.P0
  mem_degZero : ∀ x ∈ D₁.P0,
    pullbackPicardHom (toBaseChange (π := π) c k₁ (incA (k := k) (Ab := Ab) k₁) (algebraMap k₁ _)
      (incA_compat k₁)) x ∈ famDegZero c π (incA (k := k) (Ab := Ab) k₁)
  generic : ∀ (x : D₁.P0) (hx : pullbackPicardHom (toBaseChange (π := π) c k₁
      (incA (k := k) (Ab := Ab) k₁) (algebraMap k₁ _) (incA_compat k₁)) (x : _) ∈
        famDegZero c π (incA (k := k) (Ab := Ab) k₁))
    (hess : EssFT ((algebraMap (k₁ ⊗[k] Ab)
      (FractionRing (k₁ ⊗[k] Ab))).comp (incA (k := k) (Ab := Ab) k₁))),
    PtsAt.map J (algebraMap (k₁ ⊗[k] Ab)
        (FractionRing (k₁ ⊗[k] Ab))) rfl (D₁.Φ (Multiplicative.ofAdd x)) =
      M.aj _ hess (Multiplicative.ofAdd
        ⟨pullbackPicardHom (fibreMap c π (incA (k := k) (Ab := Ab) k₁) (algebraMap _
          (FractionRing (k₁ ⊗[k] Ab))))
          (pullbackPicardHom (toBaseChange (π := π) c k₁ (incA (k := k) (Ab := Ab) k₁) (algebraMap k₁ _)
            (incA_compat k₁)) (x : _)),
          mem_picDegZero_of_famDegZero' c π _ hx _⟩)

section Stage

variable [IsCommMonObj J] [IsAbelianScheme J] [IsDomain (Ab)] (M : ModelAJ c π J)
  (k₁ : Type u) [Field k₁] [Algebra k k₁] (Rr₀ : Type u) [CommRing Rr₀] [Algebra k₁ Rr₀]

/-- The general form of the `B2'` specialisation property: for any `ψ'` equal to `θ ∘ psiS`. -/
theorem spec_general (𝓛₀ : (famScheme (j := j) (cb := cb) k₁ Rr₀ π).picardGroup)
    (hdeg₀ : pullbackPicardHom (famMap (π := π) c k₁ Rr₀) 𝓛₀ ∈
      famDegZero c π (psiS (k := k) (Ab := Ab) k₁ Rr₀))
    (s₁ : PtsAt J (psiS (k := k) (Ab := Ab) k₁ Rr₀))
    (hs₁ : ∀ {L : Type u} [Field L] (θ : testRing (k := k) (Ab := Ab) k₁ Rr₀ →+* L)
        (hθ : EssFT (θ.comp (psiS (k := k) (Ab := Ab) k₁ Rr₀))),
        PtsAt.map J θ rfl s₁ =
          M.aj (θ.comp (psiS (k := k) (Ab := Ab) k₁ Rr₀)) hθ (Multiplicative.ofAdd
            ⟨pullbackPicardHom (fibreMap c π (psiS (k := k) (Ab := Ab) k₁ Rr₀) θ)
                (pullbackPicardHom (famMap (π := π) c k₁ Rr₀) 𝓛₀),
              mem_picDegZero_of_famDegZero' c π _ hdeg₀ θ⟩))
    {L : Type u} [Field L] (θ : testRing (k := k) (Ab := Ab) k₁ Rr₀ →+* L) (ψ' : Ab →+* L)
    (hψ : θ.comp (psiS (k := k) (Ab := Ab) k₁ Rr₀) = ψ') (hess' : EssFT ψ') :
    PtsAt.map J θ hψ s₁ =
      M.aj ψ' hess' (Multiplicative.ofAdd
        ⟨pullbackPicardHom (fibreMap' c π (psiS (k := k) (Ab := Ab) k₁ Rr₀) θ ψ' hψ)
            (pullbackPicardHom (famMap (π := π) c k₁ Rr₀) 𝓛₀),
          by subst hψ; exact mem_picDegZero_of_famDegZero' c π _ hdeg₀ θ⟩) := by
  subst hψ
  exact hs₁ θ hess'

/-- Fibre degree `0` of a family restricts to the slices at `K'`-points. -/
theorem famDegZero_slice (K' : Type u) [Field K'] [Algebra k K'] (Rr : Type u) [CommRing Rr]
    [Algebra K' Rr] (𝓛 : (famScheme (j := j) (cb := cb) K' Rr π).picardGroup)
    (hdeg : pullbackPicardHom (famMap (π := π) c K' Rr) 𝓛 ∈ famDegZero c π (psiS (k := k) (Ab := Ab) K' Rr))
    (ρ : Rr →ₐ[K'] K') :
    pullbackPicardHom (toBaseChange (π := π) c K' (incA (k := k) (Ab := Ab) K') (algebraMap K' _)
      (incA_compat K')) (pullbackPicardHom (sliceAt K' Rr π ρ) 𝓛) ∈
        famDegZero c π (incA (k := k) (Ab := Ab) K') := by
  simp only [famDegZero, AddSubgroup.mem_iInf, AddSubgroup.mem_comap]
  intro L _ θ
  have e := class_chain c K' Rr 𝓛 ρ θ (θ.comp (incA K')) rfl
  have hm := mem_picDegZero_fibreMap' (c := c) (π := π) (psiS (k := k) (Ab := Ab) K' Rr) hdeg (θ.comp (rhoS K' Rr ρ).toRingHom)
    (θ.comp (incA K')) ((RingHom.comp_assoc _ _ _).trans ((congrArg θ.comp (rhoS_comp_psiS K' Rr ρ)).trans rfl))
  rw [e] at hm
  exact hm

/-- **Node (EssFT).** For `k₁/k` finitely generated, `A' → Frac(k₁ ⊗_k A')` is essentially of
finite type. -/
theorem essFT_generic_incA [Algebra.EssFiniteType k k₁] [IsDomain (k₁ ⊗[k] Ab)] :
    EssFT ((algebraMap (k₁ ⊗[k] Ab)
      (FractionRing (k₁ ⊗[k] Ab))).comp (incA (k := k) (Ab := Ab) k₁)) :=
  essFT_comp _ _ (essFT_incA (k := k) (Ab := Ab) k₁) (essFT_algebraMap_fractionRing _)

/-- **Stage lemma (C).**  At a `k₁`-rational point `ρ₀`, the specialisation of `s₁` (from B2') is
`Φ_{k₁}` of the slice. -/
theorem core_k1 [Algebra.EssFiniteType k k₁] [IsDomain (k₁ ⊗[k] Ab)]
    [IsDomain Rr₀] (D₁ : RelJacobianK h c J k₁) (hC : CanonFor M k₁ D₁)
    (𝓛₀ : (famScheme (j := j) (cb := cb) k₁ Rr₀ π).picardGroup)
    (hdeg₀ : pullbackPicardHom (famMap (π := π) c k₁ Rr₀) 𝓛₀ ∈
      famDegZero c π (psiS (k := k) (Ab := Ab) k₁ Rr₀))
    (s₁ : PtsAt J (psiS (k := k) (Ab := Ab) k₁ Rr₀))
    (hs₁ : ∀ {L : Type u} [Field L] (θ : testRing (k := k) (Ab := Ab) k₁ Rr₀ →+* L)
        (hθ : EssFT (θ.comp (psiS (k := k) (Ab := Ab) k₁ Rr₀))),
        PtsAt.map J θ rfl s₁ =
          M.aj (θ.comp (psiS (k := k) (Ab := Ab) k₁ Rr₀)) hθ (Multiplicative.ofAdd
            ⟨pullbackPicardHom (fibreMap c π (psiS (k := k) (Ab := Ab) k₁ Rr₀) θ)
                (pullbackPicardHom (famMap (π := π) c k₁ Rr₀) 𝓛₀),
              mem_picDegZero_of_famDegZero' c π _ hdeg₀ θ⟩))
    (ρ₀ : Rr₀ →ₐ[k₁] k₁) :
    ∃ hx : pullbackPicardHom (sliceAt k₁ Rr₀ π ρ₀) 𝓛₀ ∈ D₁.P0,
      PtsAt.map J (rhoS (k := k) (Ab := Ab) k₁ Rr₀ ρ₀).toRingHom (rhoS_comp_psiS k₁ Rr₀ ρ₀) s₁ =
        D₁.Φ (Multiplicative.ofAdd ⟨_, hx⟩) := by
  have hxdeg := famDegZero_slice (c := c) (π := π) k₁ Rr₀ 𝓛₀ hdeg₀ ρ₀
  have hx := hC.degZero_mem _ hxdeg
  refine ⟨hx, ?_⟩
  haveI : IsSeparated J.hom := (inferInstance : IsAbelianScheme J).toIsProper.toIsSeparated
  let a : (k₁ ⊗[k] Ab) →+* FractionRing (k₁ ⊗[k] Ab) :=
    algebraMap _ _
  have hess := essFT_generic_incA (k := k) (Ab := Ab) k₁
  apply ptsAt_ext_generic (incA (k := k) (Ab := Ab) k₁)
  rw [PtsAt.map_map]
  have h1 := spec_general M k₁ Rr₀ 𝓛₀ hdeg₀ s₁ hs₁ (a.comp (rhoS (k := k) (Ab := Ab) k₁ Rr₀ ρ₀).toRingHom)
    (a.comp (incA k₁)) ((RingHom.comp_assoc _ _ _).trans
      ((congrArg a.comp (rhoS_comp_psiS k₁ Rr₀ ρ₀)))) hess
  refine h1.trans (Eq.trans ?_ (hC.generic ⟨_, hx⟩ hxdeg hess).symm)
  refine congrArg (M.aj _ hess) (congrArg Multiplicative.ofAdd (Subtype.ext ?_))
  exact class_chain c k₁ Rr₀ 𝓛₀ ρ₀ a (a.comp (incA k₁)) rfl

end Stage

section Eval

variable {h : GSetting k Cb U T cb j π}

/-- **Tail of B2 for an arbitrary point.**  A point `s ∈ J(Ā ⊗_K Rr)` (for instance the base change
of the `k₁`-point of B2') defines a morphism `ψ : V × Ū ⟶ J̄` whose values at `K`-points `ρ` are the
specialisations of `s`; so it has the prescribed values `target ρ` as soon as these specialisations
are `target ρ` (for B4: `target ρ = Rep.aj (incA K) (𝓛_ρ)` = `Φ_K(𝓛_ρ)`). -/
theorem exists_picMorphism_of_pts 
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    (Rr : Type u) [CommRing Rr] [Algebra K Rr] [IsDomain Rr] [Algebra.FiniteType K Rr]
    [IsDomain (K ⊗[k] Ab)]
    (s : PtsAt J (psiS (k := k) (Ab := Ab) K Rr))
    (target : (Rr →ₐ[K] K) → PtsAt J (incA (k := k) (Ab := Ab) K))
    (hs : ∀ ρ : Rr →ₐ[K] K,
      PtsAt.map J (rhoS (k := k) (Ab := Ab) K Rr ρ).toRingHom (rhoS_comp_psiS K Rr ρ) s = target ρ) :
    ∃ ψ : (baseChangeFun K (K ⊗[k] Ab)).obj (Over.mk (specStruct K Rr)) ⟶
        Jbar (k := k) K J,
      ∀ ρ : Rr →ₐ[K] K,
        evalAt (A' := K ⊗[k] Ab) ψ
          (constPtsMap (Algebra.ofId K (K ⊗[k] Ab))
            (constPtsMap ρ (𝟙 (Over.mk (specStruct K Rr))))) =
        (ptsBar K J (algebraMap (K ⊗[k] Ab) (K ⊗[k] Ab))).symm (target ρ) := by
  classical
  let s' : PtsAt (Jbar (k := k) K J) (algebraMap (K ⊗[k] Ab)
      (testRing (k := k) (Ab := Ab) K Rr)) :=
    (ptsBar K J (algebraMap _ (testRing (k := k) (Ab := Ab) K Rr))).symm s
  obtain ⟨ψ, hψ⟩ := exists_evalAt_eq (k := K) (A := K ⊗[k] Ab) Rr s'
  refine ⟨ψ, fun ρ => ?_⟩
  have hρ : (rhoS (k := k) (Ab := Ab) K Rr ρ).toRingHom.comp
      (algebraMap (K ⊗[k] Ab) (testRing (k := k) (Ab := Ab) K Rr)) =
        algebraMap (K ⊗[k] Ab) (K ⊗[k] Ab) :=
    RingHom.ext fun a => rhoS_algebraMap K Rr ρ a
  have e1 := evalAt_natural (rhoS (k := k) (Ab := Ab) K Rr ρ) hρ ψ
    (constPtsMap (Algebra.TensorProduct.includeRight (R := K) (A := K ⊗[k] Ab)
      (B := Rr)) (𝟙 (Over.mk (specStruct K Rr))))
  rw [hψ, constPtsMap_comp] at e1
  have e2 : (rhoS (k := k) (Ab := Ab) K Rr ρ).comp (Algebra.TensorProduct.includeRight (R := K)
      (A := K ⊗[k] Ab) (B := Rr)) = (Algebra.ofId K _).comp ρ := by
    ext r; simp [rhoS]
  have e3 : constPtsMap (Algebra.ofId K (K ⊗[k] Ab))
      (constPtsMap ρ (𝟙 (Over.mk (specStruct K Rr)))) =
      constPtsMap ((rhoS (k := k) (Ab := Ab) K Rr ρ).comp (Algebra.TensorProduct.includeRight (R := K)
        (A := K ⊗[k] Ab) (B := Rr))) (𝟙 (Over.mk (specStruct K Rr))) := by
    rw [e2, constPtsMap_comp]
  rw [e3, ← e1]
  refine (MulEquiv.eq_symm_apply (ptsBar K J (algebraMap (K ⊗[k] Ab) (K ⊗[k] Ab)))).2 ?_
  have e4 := ptsBar_map K J _ _ (rhoS (k := k) (Ab := Ab) K Rr ρ).toRingHom hρ s'
  refine e4.trans ?_
  have e5 : ptsBar K J (algebraMap (K ⊗[k] Ab) (testRing (k := k) (Ab := Ab) K Rr)) s' =
      s := MulEquiv.apply_symm_apply _ _
  rw [e5]
  exact hs ρ

end Eval

end KLOS.Descent.G.Glue

end
