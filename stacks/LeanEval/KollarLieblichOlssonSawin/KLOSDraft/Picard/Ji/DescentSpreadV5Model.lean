module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadA3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadV4Proj
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.GeomIrrNPVar

set_option maxSynthPendingDepth 3

/-!
# The model attached to a closed projective stage, with its sections

`stage_props`: the scheme-theoretic properties of the stage `X₀` (descent along the field
extension).  `exists_model_sections`: the very ample bundle `L₀' = j₀^* 𝒪(1)` with the sections
`σ = j₀^* T_i`, and the isomorphism `ι : L ≅ g^* L₀'` carrying `s_i` to `g^* σ_i`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Classical Stacks.Ample
  Stacks.ProjectiveSpaceModuli Stacks.ProjectiveFromSections Stacks.AmpleProjectiveImmersion
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji

theorem exists_iso_of_toProjectiveSpaceOver_eq {X S : Scheme.{u}} {n : ℕ} {L L' : X.Modules}
    [IsInvertibleModule X L] [IsInvertibleModule X L'] (s : Fin (n + 1) → Γ(L, ⊤))
    (hs : GeneratesStalks s) (s' : Fin (n + 1) → Γ(L', ⊤)) (hs' : GeneratesStalks s')
    (f : X ⟶ S) (h : toProjectiveSpaceOver s hs f = toProjectiveSpaceOver s' hs' f) :
    ∃ φ : L ≅ L', ∀ i, Scheme.Modules.Hom.app φ.hom ⊤ (s i) = s' i := by
  obtain ⟨-, α, hα⟩ := (eq_toProjectiveSpaceOver_iff s hs f (toProjectiveSpaceOver s hs f)).mp rfl
  obtain ⟨-, α', hα'⟩ := (eq_toProjectiveSpaceOver_iff s' hs' f (toProjectiveSpaceOver s hs f)).mp h
  refine ⟨α.symm ≪≫ α', fun i => ?_⟩
  have h1 : Scheme.Modules.Hom.app α.inv ⊤ (s i) =
      pullbackGlobalSections (toProjectiveSpaceOver s hs f) (projectiveSpaceTwistingSheaf n S)
        (projectiveSpaceCoordSection n S i) := by
    rw [← hα i]
    exact Scheme.Modules.app_inv_app α ⊤ _
  show Scheme.Modules.Hom.app α'.hom ⊤ (Scheme.Modules.Hom.app α.inv ⊤ (s i)) = _
  rw [h1, hα' i]

section Stage

variable {X : Scheme.{u}} {k : Type u} [Field k] {k₀ : Type u} [Field k₀] [CharZero k₀] [Algebra k₀ k]
  {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k₀)} {f : X ⟶ Spec (.of k)} {g : X ⟶ X₀} {N : ℕ}
  {j₀ : X₀ ⟶ projectiveSpaceOver N (Spec (.of k₀))}

/-- The properties of the original variety descend to the stage model. -/
theorem stage_props (hX : NPVar X k f) [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]
    (hdim : 3 ≤ topologicalKrullDim X) (hfp₀ : FinitePresentation f₀)
    (hpb : IsPullback g f f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))))
    (hj₀ : j₀ ≫ pullback.fst (terminal.from (Spec (.of k₀)))
      (terminal.from (projectiveSpaceAtUniverse.{u} N)) = f₀) [IsClosedImmersion j₀] :
    ∃ (_ : NPVar X₀ k₀ f₀) (_ : IsIntegral X₀) (_ : IsLocallyNoetherian X₀) (_ : IsProper f₀),
      3 ≤ topologicalKrullDim X₀ := by
  haveI : LocallyOfFinitePresentation f₀ := hfp₀.1
  have hint : IsIntegral X₀ := isIntegral_of_isPullback_fieldExtension g hpb
  have hnorm : IsNormalScheme X₀ := isNormalScheme_of_isPullback_fieldExtension g hpb hX.normal
  haveI : GeometricallyIrreducible f := Bertini.Tuple.Proved.isGeometricallyIrreducible_of_npvar hX
  haveI : GeometricallyIrreducible f₀ := geometricallyIrreducible_of_isPullback_fieldExtension g hpb
  have hprojM : IsProjectiveMorphism f₀ := ⟨N, j₀, inferInstance, hj₀⟩
  have hproj : IsProjectiveHom f₀ := isProjectiveHom_of_isProjectiveMorphism hprojM
  haveI : IrreducibleSpace X₀ := inferInstance
  have hNP : NPVar X₀ k₀ f₀ :=
    ⟨inferInstance, inferInstance, hnorm, hproj, KLOS.Ji.algClosed_of_geometricallyIrreducible' f₀⟩
  have hLN : IsLocallyNoetherian X₀ := isLocallyNoetherian_of_isProjectiveHom' hproj
  have hProp : IsProper f₀ := isProper_of_isProjectiveHom hproj
  have hdim₀ : 3 ≤ topologicalKrullDim X₀ := by
    rw [← AlgebraicGeometry.topologicalKrullDim_baseChange k₀ k g f f₀ hpb]; exact hdim
  exact ⟨hNP, hint, hLN, hProp, hdim₀⟩

end Stage

section Sections

variable {X : Scheme.{u}} {k : Type u} [Field k] {k₀ : Type u} [Field k₀] [Algebra k₀ k]
  {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k₀)} {f : X ⟶ Spec (.of k)} {g : X ⟶ X₀} {N : ℕ}
  {j₀ : X₀ ⟶ projectiveSpaceOver N (Spec (.of k₀))}

/-- The very ample bundle `j₀^* 𝒪(1)` of a closed projective stage, with the sections `j₀^* T_i`
and the isomorphism `L ≅ g^* L₀'` carrying `s_i` to `g^* σ_i`. -/
theorem exists_model_sections (L : X.Modules) [IsInvertibleModule X L]
    (s : Fin (N + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s)
    (hpb : IsPullback g f f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))))
    (hj₀ : j₀ ≫ pullback.fst (terminal.from (Spec (.of k₀)))
      (terminal.from (projectiveSpaceAtUniverse.{u} N)) = f₀)
    (hgj : g ≫ j₀ = toProjectiveSpaceOver s hs f ≫
      projectiveSpaceOverMap N (Spec.map (CommRingCat.ofHom (algebraMap k₀ k)))) :
    ∃ (L₀' : X₀.Modules) (_ : IsInvertibleModule X₀ L₀') (σ : Fin (N + 1) → Γ(L₀', ⊤))
      (hσ : GeneratesStalks σ), toProjectiveSpaceOver σ hσ f₀ = j₀ ∧
      ∃ ι : L ≅ (Scheme.Modules.pullback g).obj L₀',
        ∀ i, Scheme.Modules.Hom.app ι.hom ⊤ (s i) = pullbackGlobalSections g L₀' (σ i) := by
  let t₀ := pullbackTuple j₀ (universalTupleOver N (Spec (.of k₀)))
  have hvj : toProjectiveSpaceOver t₀.coord t₀.generates f₀ = j₀ := by
    symm
    refine (eq_toProjectiveSpaceOver_iff t₀.coord t₀.generates f₀ j₀).2
      ⟨hj₀, ⟨Iso.refl _, fun i => rfl⟩⟩
  refine ⟨t₀.bundle, t₀.isInvertible, t₀.coord, t₀.generates, hvj, ?_⟩
  have heq : toProjectiveSpaceOver s hs f =
      toProjectiveSpaceOver (fun i => pullbackGlobalSections g t₀.bundle (t₀.coord i))
        (generatesStalks_pullback t₀.coord t₀.generates g) f := by
    refine eq_toProjectiveSpaceOver_pullback t₀.coord t₀.generates g f₀ f
      (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))) hpb.w.symm _
      (toProjectiveSpaceOver_fst s hs f) ?_
    rw [hvj, ← hgj]
  exact exists_iso_of_toProjectiveSpaceOver_eq s hs _ _ f heq

end Sections

end KLOS.Ji

end
