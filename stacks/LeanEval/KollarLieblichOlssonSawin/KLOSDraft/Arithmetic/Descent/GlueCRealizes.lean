module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueCFinal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4Line
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4Assembly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueCDescent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB2fg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicardFibre

set_option maxSynthPendingDepth 3

/-!
# G3glue-C: `D.Realizes` from spreading (B4), B2', `ModelAJ.aj_natural`/`aj_fam` and `PhiCompat`

See `blueprint/B-LNT-G3-glueC.md`, section "Realizes".

Chain for `Realizes_of`: given `Rr`, `𝓛`, `P` (finite set of `K`-points):
1. (S) spread `(R, P, 𝓛)` to a finitely generated `k₁ ⊆ K` with `k₁`-rational points
   (`exists_spread_pts`);
2. (D) `𝓛₀` has fibre degree `0` on the `k₁`-test ring (`famDegZero_of_base_change`);
3. (B2') `exists_picMorphism_fg` gives `s₁ ∈ J(S₁)` with `ModelAJ` specialisations;
4. (C) at a `k₁`-point `ρ₀`, `s₁|_{ρ₀} = Φ_{k₁}(𝓛₀|_{ρ₀})` as sections of `J` over `Ā₁`
   (generic point + `CanonFor.generic` + separatedness);
5. (B) base change `s := s₁ ⊗ K ∈ J(Ā ⊗_K R)`; `PhiCompat` gives `s|_ρ = Φ_K(𝓛_ρ)`;
6. (P) `exists_picMorphism_of_pts` yields `ψ`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec KLOS.Neron.Spec.R2
  KLOS.Descent

universe u

namespace KLOS.Descent.Glue

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
  {h : Setting k U T j π} {f : k[X]} {c : Chart (j ≫ P1.toSpec k) f} {R : RelJacobian h c}

section Translate

variable {K : Type u} [Field K] [Algebra k K]

/-- Translation between the `ptsBar` and the `sectionsPullback` incarnations of `Φ(x)`. -/
theorem ptsToSections_eq_of_ptsBar (p : PtsAt R.J (incA (f := f) K))
    (q : PtsAt (Jbar K R.J) (algebraMap (K ⊗[k] Localization.Away f) (K ⊗[k] Localization.Away f)))
    (hq : q = (ptsBar K R.J (algebraMap _ (K ⊗[k] Localization.Away f))).symm p) :
    ptsToSections q = (sectionsPullback (inclA f K) R.J).symm p := by
  set y := (sectionsPullback (inclA f K) R.J).symm p with hy
  have h1 : ptsBar K R.J (algebraMap _ (K ⊗[k] Localization.Away f)) q = p := by
    rw [hq]; exact MulEquiv.apply_symm_apply _ _
  have h2 : ptsBar K R.J (algebraMap _ (K ⊗[k] Localization.Away f))
      (PtsAt.ofSection _ (algebraMap _ (K ⊗[k] Localization.Away f)) y) = p := by
    unfold ptsBar
    have key := ptsPullback_ofSection (ι := inclA f K) (J := R.J)
      (algebraMap (K ⊗[k] Localization.Away f) (K ⊗[k] Localization.Away f)) y
    have : sectionsPullback (inclA f K) R.J y = p := MulEquiv.apply_symm_apply _ _
    rw [this] at key
    refine key.trans ?_
    exact (PtsAt.map_congr (J := R.J) (rfl : algebraMap (K ⊗[k] Localization.Away f)
      (K ⊗[k] Localization.Away f) = RingHom.id _) _ (RingHom.id_comp _) p).trans
      (PtsAt.map_id (J := R.J) p)
  have h3 : q = PtsAt.ofSection _ (algebraMap _ (K ⊗[k] Localization.Away f)) y :=
    (ptsBar K R.J (algebraMap _ (K ⊗[k] Localization.Away f))).injective (h1.trans h2.symm)
  rw [h3]
  exact ptsToSections_ofSection (J := baseChangeOver (inclA f K) R.J) y

end Translate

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
  simpa [PtsAt.map, ptsHom] using this

end Generic

/-- **`D₁` is the canonical `Φ` of the `ModelAJ` `M`** (over a field `k₁ ⊆ K` finitely generated
over `k`): classes of `T_{k₁}` of fibre degree `0` over `Ū_{k₁}` are in `P0`, and `Φ_{k₁}` agrees
with `M.aj` at the generic point of `Ū_{k₁}`. -/
structure CanonFor [IsDomain (Localization.Away f)] (M : ModelAJ c π R.J) (k₁ : Type u) [Field k₁]
    [Algebra k k₁] [IsDomain (k₁ ⊗[k] Localization.Away f)] (D₁ : RelJacobianK h c R k₁) : Prop where
  degZero_mem : ∀ x : (baseChangeK (j ≫ P1.toSpec k) π k₁).picardGroup,
    pullbackPicardHom (toBaseChange (π := π) c k₁ (incA (f := f) k₁) (algebraMap k₁ _)
      (incA_compat k₁)) x ∈ famDegZero c π (incA (f := f) k₁) → x ∈ D₁.P0
  mem_degZero : ∀ x ∈ D₁.P0,
    pullbackPicardHom (toBaseChange (π := π) c k₁ (incA (f := f) k₁) (algebraMap k₁ _)
      (incA_compat k₁)) x ∈ famDegZero c π (incA (f := f) k₁)
  generic : ∀ (x : D₁.P0) (hx : pullbackPicardHom (toBaseChange (π := π) c k₁
      (incA (f := f) k₁) (algebraMap k₁ _) (incA_compat k₁)) (x : _) ∈
        famDegZero c π (incA (f := f) k₁))
    (hess : EssFT ((algebraMap (k₁ ⊗[k] Localization.Away f)
      (FractionRing (k₁ ⊗[k] Localization.Away f))).comp (incA (f := f) k₁))),
    PtsAt.map R.J (algebraMap (k₁ ⊗[k] Localization.Away f)
        (FractionRing (k₁ ⊗[k] Localization.Away f))) rfl (D₁.Φ (Multiplicative.ofAdd x)) =
      M.aj _ hess (Multiplicative.ofAdd
        ⟨pullbackPicardHom (fibreMap c π (incA (f := f) k₁) (algebraMap _
          (FractionRing (k₁ ⊗[k] Localization.Away f))))
          (pullbackPicardHom (toBaseChange (π := π) c k₁ (incA (f := f) k₁) (algebraMap k₁ _)
            (incA_compat k₁)) (x : _)),
          mem_picDegZero_of_famDegZero' c π _ hx _⟩)

section Stage

variable [IsDomain (Localization.Away f)] (M : ModelAJ c π R.J)
  (k₁ : Type u) [Field k₁] [Algebra k k₁] (Rr₀ : Type u) [CommRing Rr₀] [Algebra k₁ Rr₀]

/-- The general form of the `B2'` specialisation property: for any `ψ'` equal to `θ ∘ psiS`. -/
theorem spec_general (𝓛₀ : (famScheme (j := j) k₁ Rr₀ π).picardGroup)
    (hdeg₀ : pullbackPicardHom (famMap (π := π) c k₁ Rr₀) 𝓛₀ ∈
      famDegZero c π (psiS (f := f) k₁ Rr₀))
    (s₁ : PtsAt R.J (psiS (f := f) k₁ Rr₀))
    (hs₁ : ∀ {L : Type u} [Field L] (θ : testRing (f := f) k₁ Rr₀ →+* L)
        (hθ : EssFT (θ.comp (psiS (f := f) k₁ Rr₀))),
        PtsAt.map R.J θ rfl s₁ =
          M.aj (θ.comp (psiS (f := f) k₁ Rr₀)) hθ (Multiplicative.ofAdd
            ⟨pullbackPicardHom (fibreMap c π (psiS (f := f) k₁ Rr₀) θ)
                (pullbackPicardHom (famMap (π := π) c k₁ Rr₀) 𝓛₀),
              mem_picDegZero_of_famDegZero' c π _ hdeg₀ θ⟩))
    {L : Type u} [Field L] (θ : testRing (f := f) k₁ Rr₀ →+* L) (ψ' : Localization.Away f →+* L)
    (hψ : θ.comp (psiS (f := f) k₁ Rr₀) = ψ') (hess' : EssFT ψ') :
    PtsAt.map R.J θ hψ s₁ =
      M.aj ψ' hess' (Multiplicative.ofAdd
        ⟨pullbackPicardHom (fibreMap' c π (psiS (f := f) k₁ Rr₀) θ ψ' hψ)
            (pullbackPicardHom (famMap (π := π) c k₁ Rr₀) 𝓛₀),
          by subst hψ; exact mem_picDegZero_of_famDegZero' c π _ hdeg₀ θ⟩) := by
  subst hψ
  exact hs₁ θ hess'

-- Elaboration needs ~250–400k heartbeats under a `--full` build (the 200k default times out).
set_option maxHeartbeats 400000 in
/-- Fibre degree `0` of a family restricts to the slices at `K'`-points. -/
theorem famDegZero_slice (K' : Type u) [Field K'] [Algebra k K'] (Rr : Type u) [CommRing Rr]
    [Algebra K' Rr] (𝓛 : (famScheme (j := j) K' Rr π).picardGroup)
    (hdeg : pullbackPicardHom (famMap (π := π) c K' Rr) 𝓛 ∈ famDegZero c π (psiS (f := f) K' Rr))
    (ρ : Rr →ₐ[K'] K') :
    pullbackPicardHom (toBaseChange (π := π) c K' (incA (f := f) K') (algebraMap K' _)
      (incA_compat K')) (pullbackPicardHom (sliceAt K' Rr π ρ) 𝓛) ∈
        famDegZero c π (incA (f := f) K') := by
  simp only [famDegZero, AddSubgroup.mem_iInf, AddSubgroup.mem_comap]
  intro L _ θ
  have e := class_chain c K' Rr 𝓛 ρ θ (θ.comp (incA K')) rfl
  have hm := mem_picDegZero_fibreMap' (c := c) (π := π) (psiS (f := f) K' Rr) hdeg (θ.comp (rhoS K' Rr ρ).toRingHom)
    (θ.comp (incA K')) ((RingHom.comp_assoc _ _ _).trans ((congrArg θ.comp (rhoS_comp_psiS K' Rr ρ)).trans rfl))
  rw [e] at hm
  exact hm

/-- **Node (EssFT).** For `k₁/k` finitely generated, `A' → Frac(k₁ ⊗_k A')` is essentially of
finite type. -/
theorem essFT_generic_incA [Algebra.EssFiniteType k k₁] [IsDomain (k₁ ⊗[k] Localization.Away f)] :
    EssFT ((algebraMap (k₁ ⊗[k] Localization.Away f)
      (FractionRing (k₁ ⊗[k] Localization.Away f))).comp (incA (f := f) k₁)) :=
  essFT_comp _ _ (essFT_incA f k₁) (essFT_algebraMap_fractionRing _)

-- Elaboration needs ~250–400k heartbeats under a `--full` build (the 200k default times out).
set_option maxHeartbeats 400000 in
/-- **Stage lemma (C).**  At a `k₁`-rational point `ρ₀`, the specialisation of `s₁` (from B2') is
`Φ_{k₁}` of the slice. -/
theorem core_k1 [Algebra.EssFiniteType k k₁] [IsDomain (k₁ ⊗[k] Localization.Away f)]
    [IsDomain Rr₀] (D₁ : RelJacobianK h c R k₁) (hC : CanonFor M k₁ D₁)
    (𝓛₀ : (famScheme (j := j) k₁ Rr₀ π).picardGroup)
    (hdeg₀ : pullbackPicardHom (famMap (π := π) c k₁ Rr₀) 𝓛₀ ∈
      famDegZero c π (psiS (f := f) k₁ Rr₀))
    (s₁ : PtsAt R.J (psiS (f := f) k₁ Rr₀))
    (hs₁ : ∀ {L : Type u} [Field L] (θ : testRing (f := f) k₁ Rr₀ →+* L)
        (hθ : EssFT (θ.comp (psiS (f := f) k₁ Rr₀))),
        PtsAt.map R.J θ rfl s₁ =
          M.aj (θ.comp (psiS (f := f) k₁ Rr₀)) hθ (Multiplicative.ofAdd
            ⟨pullbackPicardHom (fibreMap c π (psiS (f := f) k₁ Rr₀) θ)
                (pullbackPicardHom (famMap (π := π) c k₁ Rr₀) 𝓛₀),
              mem_picDegZero_of_famDegZero' c π _ hdeg₀ θ⟩))
    (ρ₀ : Rr₀ →ₐ[k₁] k₁) :
    ∃ hx : pullbackPicardHom (sliceAt k₁ Rr₀ π ρ₀) 𝓛₀ ∈ D₁.P0,
      PtsAt.map R.J (rhoS (f := f) k₁ Rr₀ ρ₀).toRingHom (rhoS_comp_psiS k₁ Rr₀ ρ₀) s₁ =
        D₁.Φ (Multiplicative.ofAdd ⟨_, hx⟩) := by
  have hxdeg := famDegZero_slice (c := c) (π := π) k₁ Rr₀ 𝓛₀ hdeg₀ ρ₀
  have hx := hC.degZero_mem _ hxdeg
  refine ⟨hx, ?_⟩
  haveI : IsSeparated R.J.hom := (inferInstance : IsAbelianScheme R.J).toIsProper.toIsSeparated
  let a : (k₁ ⊗[k] Localization.Away f) →+* FractionRing (k₁ ⊗[k] Localization.Away f) :=
    algebraMap _ _
  have hess := essFT_generic_incA (f := f) k₁
  apply ptsAt_ext_generic (incA (f := f) k₁)
  rw [PtsAt.map_map]
  have h1 := spec_general M k₁ Rr₀ 𝓛₀ hdeg₀ s₁ hs₁ (a.comp (rhoS (f := f) k₁ Rr₀ ρ₀).toRingHom)
    (a.comp (incA k₁)) ((RingHom.comp_assoc _ _ _).trans
      ((congrArg a.comp (rhoS_comp_psiS k₁ Rr₀ ρ₀)))) hess
  refine h1.trans (Eq.trans ?_ (hC.generic ⟨_, hx⟩ hxdeg hess).symm)
  refine congrArg (M.aj _ hess) (congrArg Multiplicative.ofAdd (Subtype.ext ?_))
  exact class_chain c k₁ Rr₀ 𝓛₀ ρ₀ a (a.comp (incA k₁)) rfl

end Stage


section Nodes2

/-- A finitely generated intermediate field is essentially of finite type. -/
theorem essFT_of_fg (K : Type u) [Field K] [Algebra k K] (k₁ : IntermediateField k K) (hk : k₁.FG) :
    Algebra.EssFiniteType k (k₁ : Type u) :=
  IntermediateField.essFiniteType_iff.mpr hk

/-- `k₁ ⊗_k k[X]_f` is a domain. -/
theorem isDomain_tensor_away (hf : f ≠ 0) (k₁ : Type u) [Field k₁] [Algebra k k₁] :
    IsDomain (k₁ ⊗[k] Localization.Away f) := bar_isDomain f k₁ hf

end Nodes2

-- Elaboration needs ~250–400k heartbeats under a `--full` build (the 200k default times out).
set_option maxHeartbeats 400000 in
/-- **`Realizes` from the finitely generated stages** (all inputs as hypotheses).
`hPhi`: for every finitely generated subfield `k₁ ⊆ K` there is a canonical `D₁` over `k₁`
compatible with `D` (`PhiCompat`).  `hSpread` is the form of B4's `exists_spread` that we need
(`k₁`-rational points; see the blueprint). -/
theorem RelJacobianK.realizes_of [CharZero k] [IsDomain (Localization.Away f)] (hf : f ≠ 0)
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] [Algebra.IsAlgebraic k K]
    (D : RelJacobianK h c R K)
    (M : ModelAJ c π R.J)
    (hPhi : ∀ k₁ : IntermediateField k K, k₁.FG →
      ∀ [IsDomain ((k₁ : Type u) ⊗[k] Localization.Away f)],
      ∃ D₁ : RelJacobianK h c R k₁, PhiCompat R K D k₁ D₁ ∧ CanonFor M (k₁ : Type u) D₁) :
    D.Realizes := by
  classical
  intro Rr _ _ _ _ _ 𝓛 hdeg P
  haveI : IsSeparated R.J.hom := (inferInstance : IsAbelianScheme R.J).toIsProper.toIsSeparated
  -- (S) spread out
  obtain ⟨k₁, -, hk₁, Rr₀, _, _, _, _, _, e, w₀, 𝓛₀, hw, hφ, hL⟩ :=
    exists_spread_pts (j := j) (π := π) h K Rr (fun i : Fin P.card => (P.equivFin.symm i).1) 𝓛
      ⊥ (IntermediateField.fg_bot)
  haveI : Algebra.EssFiniteType k (k₁ : Type u) := essFT_of_fg K k₁ hk₁
  haveI : IsDomain ((k₁ : Type u) ⊗[k] Localization.Away f) := isDomain_tensor_away hf _
  obtain ⟨D₁, hcompat, hcanon⟩ := hPhi k₁ hk₁
  let φ : Rr₀ →+* Rr := e.toRingEquiv.toRingHom.comp
    (Algebra.TensorProduct.includeRight : Rr₀ →ₐ[(k₁ : Type u)] K ⊗[(k₁ : Type u)] Rr₀).toRingHom
  -- (D) degree descent
  haveI : IsDomain (K ⊗[k] Localization.Away f) := isDomain_tensor_away hf K
  haveI : IsDomain (testRing (f := f) (k₁ : Type u) Rr₀) := testRing_isDomain' f (k₁ : Type u) Rr₀ hf
  haveI : IsDomain (testRing (f := f) K Rr) := isDomain_testRing (f := f) K Rr
  have hdeg₀ := famDegZero_descent (π := π) (k₁ : Type u) K Rr₀ Rr φ hφ h c 𝓛₀ 𝓛 hL hdeg
  -- (B2')
  obtain ⟨s₁, hs₁⟩ := exists_picMorphism_fg c M hf (k₁ : Type u) Rr₀ 𝓛₀ hdeg₀
  -- (B) base change to `K`
  let ι := testMap (f := f) (k₁ : Type u) K Rr₀ Rr φ hφ
  let s : PtsAt R.J (psiS (f := f) K Rr) :=
    PtsAt.map R.J ι (testMap_comp_psiS (f := f) (k₁ : Type u) K Rr₀ Rr φ hφ) s₁
  have key : ∀ (i : Fin P.card) (ρ : Rr →ₐ[K] K), ρ = (P.equivFin.symm i).1 →
      ∃ hx : pullbackPicardHom (sliceAt K Rr π ρ) 𝓛 ∈ D.P0,
        PtsAt.map R.J (rhoS (f := f) K Rr ρ).toRingHom
          (rhoS_comp_psiS K Rr _) s = D.Φ (Multiplicative.ofAdd ⟨_, hx⟩) := by
    intro i ρ hρi
    have hρ : ρ.toRingHom.comp φ = (algebraMap (k₁ : Type u) K).comp (w₀ i).toRingHom := by
      refine RingHom.ext fun r => ?_
      rw [hρi]
      exact hw i r
    obtain ⟨hx₀, h₀⟩ := core_k1 M (k₁ : Type u) Rr₀ D₁ hcanon 𝓛₀ hdeg₀ s₁ hs₁ (w₀ i)
    obtain ⟨hxK, hΦ⟩ := hcompat ⟨_, hx₀⟩
    have hcls : pullbackPicardHom (sliceAt K Rr π ρ) 𝓛 =
        pullbackPicardHom (baseChangeStageMap (j := j) (π := π) (k₁ : Type u) K)
          (pullbackPicardHom (sliceAt (k₁ : Type u) Rr₀ π (w₀ i)) 𝓛₀) := by
      rw [← hL, ← pullbackPicardHom_comp_apply, slice_famSpread (j := j) (π := π)
        (k₁ : Type u) K Rr₀ Rr φ hφ (w₀ i) ρ hρ, pullbackPicardHom_comp_apply]
    have hx' : pullbackPicardHom (sliceAt K Rr π ρ) 𝓛 ∈ D.P0 := hcls ▸ hxK
    refine ⟨hx', ?_⟩
    have hT2 := rhoS_testMap (f := f) (k₁ : Type u) K Rr₀ Rr φ hφ (w₀ i) ρ
      (fun r => by rw [hρi]; exact hw i r)
    have e1 : PtsAt.map R.J (rhoS (f := f) K Rr ρ).toRingHom (rhoS_comp_psiS K Rr ρ) s =
        PtsAt.map R.J (mapT f (IsScalarTower.toAlgHom k (k₁ : Type u) K)).toRingHom
          (mapT_comp_inclA f _)
          (PtsAt.map R.J (rhoS (f := f) (k₁ : Type u) Rr₀ (w₀ i)).toRingHom
            (rhoS_comp_psiS _ _ _) s₁) := by
      refine (PtsAt.map_map R.J _ _ _ _ s₁).trans ?_
      refine Eq.trans ?_ (PtsAt.map_map R.J _ _ _ _ s₁).symm
      exact PtsAt.map_congr R.J hT2 _ _ s₁
    rw [e1, h₀]
    have hΦ' : D.Φ (Multiplicative.ofAdd ⟨_, hx'⟩) = D.Φ (Multiplicative.ofAdd ⟨_, hxK⟩) :=
      congrArg (fun z => D.Φ (Multiplicative.ofAdd z)) (Subtype.ext hcls)
    rw [hΦ', hΦ]
    rfl
  -- (P) the morphism
  haveI : IsDomain (K ⊗[k] Localization.Away f) := isDomain_tensor_away hf K
  obtain ⟨ψ, hψ⟩ := exists_picMorphism_of_pts c R K Rr s
    (fun ρ => PtsAt.map R.J (rhoS (f := f) K Rr ρ).toRingHom (rhoS_comp_psiS K Rr ρ) s)
    (fun ρ => rfl)
  refine ⟨ψ, fun ρ hρ => ?_⟩
  obtain ⟨hx, hΦ⟩ := key (P.equivFin ⟨ρ, hρ⟩) ρ (by simp)
  refine ⟨hx, ptsToSections_eq_of_ptsBar _ _ ?_⟩
  rw [hψ ρ, hΦ]

end KLOS.Descent.Glue

end
