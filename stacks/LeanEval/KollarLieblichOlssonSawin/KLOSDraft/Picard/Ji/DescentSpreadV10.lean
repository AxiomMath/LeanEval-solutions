module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.BaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Veronese
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadA1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadV2Field
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadV3Stage
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadV5Model
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadV6
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadV9Basis
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadB4

set_option maxSynthPendingDepth 3

/-!
# Assembly of `exists_spread_model`

The model `(X₀, L₀')` over `k₀` is built from a closed projective stage; its `k₀`-structure
`embₗ : Γ(X₀, L₀'^d) → Γ(X, L^d)` gives a `k`-basis of `Γ(X, L^d)`; the coordinates of a `k`-basis
of `V` in it generate a finitely generated extension `k₁ ⊇ k₀`, over which the stage is base
changed; `V` is defined over `k₁` (`mem_span_of_mem_subspace`) and the Veronese condition is carried
by `embX_isMonomial`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Classical Stacks.Ample
  Stacks.ProjectiveFromSections
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k]

theorem exists_spread_model_proof {f : X ⟶ Spec (.of k)} (hX : NPVar X k f)
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (hdim : 3 ≤ topologicalKrullDim X)
    (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀]
    (hL₀ : IsVeryAmpleModule f L₀) {d : ℕ} (hd : 2 ≤ d)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPowModule X L₀ (d : ℤ))]
    (V : Submodule k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))))
    (hV : ContainsVeronese f L₀ d V) :
    ∃ (k₀ : Type u) (_ : Field k₀) (_ : Algebra k₀ k) (_ : CharZero k₀)
      (_ : Algebra.EssFiniteType ℚ k₀)
      (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of k₀)) (_ : NPVar X₀ k₀ f₀) (_ : IsIntegral X₀)
      (_ : IsLocallyNoetherian X₀) (_ : IsProper f₀) (_ : 3 ≤ topologicalKrullDim X₀)
      (L₀' : X₀.Modules) (_ : SheafOfModules.IsInvertible X₀.presheaf X₀.ringCatSheaf.2 L₀')
      (_ : IsVeryAmpleModule f₀ L₀')
      (_ : SheafOfModules.IsInvertible X₀.presheaf X₀.ringCatSheaf.2
        (tensorPowModule X₀ L₀' (d : ℤ)))
      (V₀ : Submodule k₀ (Stacks.Bertini.globalSections k₀ f₀ (tensorPowModule X₀ L₀' (d : ℤ))))
      (_ : ContainsVeronese f₀ L₀' d V₀)
      (e : Bertini.baseChange f₀ k ≅ X) (_ : e.hom ≫ f = Lefschetz.bcStruct f₀ k)
      (_ : Nonempty ((Scheme.Modules.pullback e.hom).obj (tensorPowModule X L₀ (d : ℤ)) ≅
        Lefschetz.bcModule f₀ k (tensorPowModule X₀ L₀' (d : ℤ))))
      (n : ℕ) (b₀ : Module.Basis (Fin n) k₀ V₀) (b : Module.Basis (Fin n) k V)
      (emb : V₀ →ₛₗ[algebraMap k₀ k] V), (∀ i, emb (b₀ i) = b i) ∧
      ∀ s₀ : V₀, ∃ eZ : Bertini.baseChange
          ((zs f₀ (tensorPowModule X₀ L₀' (d : ℤ)) s₀.1).subschemeι ≫ f₀) k ≅
          (zs f (tensorPowModule X L₀ (d : ℤ)) (emb s₀).1).subscheme,
        eZ.hom ≫ (zs f (tensorPowModule X L₀ (d : ℤ)) (emb s₀).1).subschemeι =
          Lefschetz.bcMap (f := f₀) k (zs f₀ (tensorPowModule X₀ L₀' (d : ℤ)) s₀.1).subschemeι ≫
            e.hom := by
  classical
  haveI := hX.charZero
  obtain ⟨N, s, hs, hci, hVer⟩ := hV
  haveI : IsClosedImmersion (toProjectiveSpaceOver s hs f) := hci
  have hfp : FinitePresentation f := by
    haveI := locallyOfFiniteType_of_isProjectiveHom hX.proj
    haveI := quasiCompact_of_isProjectiveHom hX.proj
    haveI := isSeparated_of_isProjectiveHom hX.proj
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  -- the stage over `k₀`
  obtain ⟨k₀, _, _, _, _, X₀, f₀, g₀, j₀, hfp₀, hpb₀, hj₀, hgj₀, hcl₀⟩ :=
    exists_closedImmersion_stage f hfp N (toProjectiveSpaceOver s hs f)
      (toProjectiveSpaceOver_fst s hs f)
  haveI := hcl₀
  obtain ⟨hNP₀, hint₀, hLN₀, hProp₀, hdim₀⟩ := stage_props hX hdim hfp₀ hpb₀ hj₀
  obtain ⟨M₀, hinv₀, σ, hσ, hσj, ι₀, hι₀⟩ := exists_model_sections L₀ s hs hpb₀ hj₀ hgj₀
  haveI := hinv₀
  have hd1 : 1 ≤ d := by omega
  let e₀ : Bertini.baseChange f₀ k ≅ X := hpb₀.isoPullback.symm
  have he₀ : e₀.hom ≫ f = Lefschetz.bcStruct f₀ k := hpb₀.isoPullback_inv_snd
  have heg₀ : e₀.hom ≫ g₀ = Lefschetz.bcProj f₀ k := hpb₀.isoPullback_inv_fst
  -- a `k`-basis of `Γ(X, L₀^d)` coming from the model over `k₀`
  haveI : FiniteDimensional k₀ (Stacks.Bertini.globalSections k₀ f₀ (tensorPowModule X₀ M₀ (d : ℤ))) :=
    finiteDimensional_globalSections f₀ _
  haveI : FiniteDimensional k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))) :=
    finiteDimensional_globalSections f _
  let w := Module.finBasis k₀ (Stacks.Bertini.globalSections k₀ f₀ (tensorPowModule X₀ M₀ (d : ℤ)))
  obtain ⟨bU, hbU⟩ := exists_kbasis e₀ g₀ heg₀ M₀ L₀ ι₀ f he₀ d w
  let v := Module.finBasis k V
  -- the coordinates of `v` in `bU`, and the field `k₁` they generate over `k₀`
  obtain ⟨k₁, _, _, _, _, hcz₁, hess₁, hc⟩ := exists_enlarge' (k₀ := k₀)
    (fun p : Fin (Module.finrank k V) × Fin (Module.finrank k₀
      (Stacks.Bertini.globalSections k₀ f₀ (tensorPowModule X₀ M₀ (d : ℤ)))) =>
        bU.repr (v p.1 : Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))) p.2)
  choose c' hc' using hc
  -- the base changed stage over `k₁`
  have hqp : Spec.map (CommRingCat.ofHom (algebraMap k₁ k)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k₀ k₁)) =
      Spec.map (CommRingCat.ofHom (algebraMap k₀ k)) := by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x => (IsScalarTower.algebraMap_apply k₀ k₁ k x).symm)
  obtain ⟨X₁, f₁, g₁, j₁, hh, hfp₁, hpb₁, hj₁, hgj₁, hcl₁, hgh, hf1, hj1h, hpbh⟩ :=
    exists_stage_baseChange N f₀ j₀ hj₀ hfp₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k₁)))
      (Spec.map (CommRingCat.ofHom (algebraMap k₁ k))) f g₀ (toProjectiveSpaceOver s hs f)
      (toProjectiveSpaceOver_fst s hs f) (by rw [hqp]; exact hpb₀) (by rw [hqp]; exact hgj₀)
  haveI := hcl₁
  obtain ⟨hNP₁, hint₁, hLN₁, hProp₁, hdim₁⟩ := stage_props hX hdim hfp₁ hpb₁ hj₁
  -- the bundle on the new stage
  let M₁ : X₁.Modules := (Scheme.Modules.pullback hh).obj M₀
  let σ₁ : Fin (N + 1) → Γ(M₁, ⊤) := fun i => pullbackGlobalSections hh M₀ (σ i)
  have hσ₁ : GeneratesStalks σ₁ := generatesStalks_pullback σ hσ hh
  have hσ₁j : toProjectiveSpaceOver σ₁ hσ₁ f₁ = j₁ :=
    (eq_toProjectiveSpaceOver_pullback σ hσ hh f₀ f₁
      (Spec.map (CommRingCat.ofHom (algebraMap k₀ k₁))) hf1 j₁ hj₁
      (by rw [hj1h, hσj])).symm
  have hva₁ : IsVeryAmpleModule f₁ M₁ := ⟨N, σ₁, hσ₁, by rw [hσ₁j]; exact hcl₁⟩
  let ι₁ : L₀ ≅ (Scheme.Modules.pullback g₁).obj M₁ := iotaComp g₀ g₁ hh hgh M₀ L₀ ι₀
  have hι₁ : ∀ i, Scheme.Modules.Hom.app ι₁.hom ⊤ (s i) = pullbackGlobalSections g₁ M₁ (σ₁ i) :=
    fun i => iotaComp_app g₀ g₁ hh hgh M₀ L₀ ι₀ (σ i) (s i) (hι₀ i)
  let e₁ : Bertini.baseChange f₁ k ≅ X := hpb₁.isoPullback.symm
  have he₁ : e₁.hom ≫ f = Lefschetz.bcStruct f₁ k := hpb₁.isoPullback_inv_snd
  have heg₁ : e₁.hom ≫ g₁ = Lefschetz.bcProj f₁ k := hpb₁.isoPullback_inv_fst
  -- the sections maps of the two stages, and their compatibility
  let emb₀ := embₗ f₀ e₀ g₀ heg₀ M₀ L₀ ι₀ f he₀ d
  let emb₁ := embₗ f₁ e₁ g₁ heg₁ M₁ L₀ ι₁ f he₁ d
  let ψ : Stacks.Bertini.globalSections k₀ f₀ (tensorPowModule X₀ M₀ (d : ℤ)) →
      Stacks.Bertini.globalSections k₁ f₁ (tensorPowModule X₁ M₁ (d : ℤ)) :=
    fun x => psiH hh M₀ d x
  have hψ : ∀ x, emb₁ (ψ x) = emb₀ x := fun x => by
    have h1 := embₗ_apply f₁ e₁ g₁ heg₁ M₁ L₀ ι₁ f he₁ d (ψ x)
    have h2 := embₗ_apply f₀ e₀ g₀ heg₀ M₀ L₀ ι₀ f he₀ d x
    exact h1.trans ((embX_psiH g₀ g₁ hh hgh M₀ L₀ ι₀ s σ hι₀ hσ d hd1 x).trans h2.symm)
  let u : Fin (Module.finrank k V) → Stacks.Bertini.globalSections k₁ f₁
      (tensorPowModule X₁ M₁ (d : ℤ)) := fun i => ∑ j, c' (i, j) • ψ (w j)
  have hu : ∀ i, emb₁ (u i) = (v i : Stacks.Bertini.globalSections k f
      (tensorPowModule X L₀ (d : ℤ))) := fun i => by
    have hw : ∀ j, emb₀ (w j) = bU j := fun j => (hbU j).symm
    simp only [u, map_sum, map_smulₛₗ, hψ, hc', hw]
    exact bU.sum_repr _
  haveI := hProp₁
  have hbc : ∀ (ι' : Type u) (b' : Module.Basis ι' k₁
      (Stacks.Bertini.globalSections k₁ f₁ (tensorPowModule X₁ M₁ (d : ℤ)))),
      ∃ b'' : Module.Basis ι' k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))),
        ∀ i, b'' i = emb₁ (b' i) :=
    fun ι' b' => exists_kbasis e₁ g₁ heg₁ M₁ L₀ ι₁ f he₁ d b'
  have hli := linearIndependent_of_basis_image emb₁ V v u hu
  have hmem := mem_span_of_mem_subspace emb₁ hbc V v u hu
  have hsub : ∀ x ∈ Submodule.span k₁ (Set.range u), emb₁ x ∈ V := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [hu]
      exact (v i).2
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact V.add_mem hy hz
    | smul c y _ hy => rw [map_smulₛₗ]; exact V.smul_mem _ hy
  refine ⟨k₁, inferInstance, inferInstance, hcz₁, hess₁, X₁, f₁, hNP₁, hint₁, hLN₁, hProp₁, hdim₁,
    M₁, inferInstance, hva₁, inferInstance, Submodule.span k₁ (Set.range u), ?_, e₁, he₁,
    ⟨eLX f₁ e₁ g₁ heg₁ M₁ L₀ ι₁ d⟩, Module.finrank k V, Module.Basis.span hli, v,
    LinearMap.codRestrict V (emb₁ ∘ₛₗ (Submodule.span k₁ (Set.range u)).subtype)
      (fun x => hsub x.1 x.2), ?_, ?_⟩
  · -- ContainsVeronese
    refine ⟨N, σ₁, hσ₁, by rw [hσ₁j]; exact hcl₁, ?_⟩
    refine Submodule.span_le.2 ?_
    intro x hx
    obtain ⟨t, ht, hxt⟩ := hx
    rw [hxt]
    refine hmem _ ?_
    have h1 := embX_isMonomial g₁ M₁ L₀ ι₁ s σ₁ hι₁ ht
    have h2 := embₗ_apply f₁ e₁ g₁ heg₁ M₁ L₀ ι₁ f he₁ d t
    exact h2 ▸ hVer (Submodule.subset_span ⟨_, h1, rfl⟩)
  · intro i
    apply Subtype.ext
    show emb₁ ((Module.Basis.span hli i : Submodule.span k₁ (Set.range u)) : _) = _
    rw [Module.Basis.span_apply]
    exact hu i
  · intro s₀
    refine exists_zeroScheme_iso f₁ e₁ (tensorPowModule X₁ M₁ (d : ℤ))
      (tensorPowModule X L₀ (d : ℤ)) (eLX f₁ e₁ g₁ heg₁ M₁ L₀ ι₁ d) s₀.1 _ ?_
    have h2 := embₗ_apply f₁ e₁ g₁ heg₁ M₁ L₀ ι₁ f he₁ d s₀.1
    have h3 := eLX_embX f₁ e₁ g₁ heg₁ M₁ L₀ ι₁ d s₀.1
    exact (congrArg (fun z => Scheme.Modules.Hom.app (eLX f₁ e₁ g₁ heg₁ M₁ L₀ ι₁ d).hom ⊤
      (pullbackGlobalSections e₁.hom _ z)) h2).trans h3

end KLOS.Ji

end
