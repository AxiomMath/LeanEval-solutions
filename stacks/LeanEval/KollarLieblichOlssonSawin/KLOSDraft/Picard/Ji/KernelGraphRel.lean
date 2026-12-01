module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import StacksFrontier.AlgebraicGeometry.TwistPullbackRatio.Comparison
public import StacksFrontier.AlgebraicGeometry.TensorSectionNonvanishing.ProjTwistChartBijective
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Comparison
public import StacksFrontier.AlgebraicGeometry.Chow.ChernCap42.DivisorOfSectionCycle
public import StacksFrontier.AlgebraicGeometry.EnriquesSeveriZariski.SectionSelection

set_option maxSynthPendingDepth 3

/-!
# The graph relation `σᵢ T_j = σ_j Tᵢ` on the graph closure

Split out of `KernelZero.lean` so that it can be used without the heavier `PnIso` imports.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji

theorem appLE_congr_hom {A B : Scheme.{u}} {g₁ g₂ : A ⟶ B} (e : g₁ = g₂) (U : B.Opens) (V : A.Opens)
    (h₁ : V ≤ g₁ ⁻¹ᵁ U) (h₂ : V ≤ g₂ ⁻¹ᵁ U) : g₁.appLE U V h₁ = g₂.appLE U V h₂ := by
  subst e; rfl


section Ext

/-- **Sections of an invertible module on an integral locally noetherian scheme are determined by
their restriction to any open containing the generic point.** -/
theorem eq_of_resM_eq_of_generic {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X']
    (M : X'.Modules) [Stacks.Ample.IsInvertibleModule X' M] {W V : X'.Opens} (hVW : V ≤ W)
    (hη : genericPoint X' ∈ V) {a b : Γ(M, W)}
    (h : M.presheaf.map (homOfLE hVW).op a = M.presheaf.map (homOfLE hVW).op b) : a = b := by
  haveI := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule M
  refine injective_generic_germ_of_isTorsionFree M
    (Stacks.AlgebraicGeometry.ReflexiveModules.isTorsionFree_of_isInvertibleModule M)
    (hVW hη) ?_
  have h1 := TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE hVW) (genericPoint X') hη a
  have h2 := TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE hVW) (genericPoint X') hη b
  rw [← h1, ← h2, h]

end Ext

section Restrict

open TopologicalSpace in
/-- Sections over `V ⊆ W` pulled back by `g`, read as global sections of the open subscheme `V`. -/
theorem topIso_inv_appLE_res {X' Z : Scheme.{u}} (g : X' ⟶ Z) (D : Z.Opens) (W V : X'.Opens)
    (hVW : V ≤ W) (e : W ≤ g ⁻¹ᵁ D) (x : Γ(Z, D)) :
    V.topIso.inv (X'.presheaf.map (homOfLE hVW).op (g.appLE D W e x)) =
      (V.ι ≫ g).appLE D ⊤ (le_trans (Stacks.AlgebraicGeometry.ProjTwistMono.preimage_self_eq_top V).ge
          ((Opens.map V.ι.base).map (homOfLE (hVW.trans e))).le) x := by
  have h1 := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_map g (U := D) (V := W) (V' := V) e (homOfLE hVW).op) x
  rw [ConcreteCategory.comp_apply] at h1
  have h2 := ConcreteCategory.congr_hom
    (Stacks.TwistPullbackPinned.appLE_comp_topIso_inv g V D (hVW.trans e)) x
  rw [ConcreteCategory.comp_apply] at h2
  rw [h1]
  exact h2

end Restrict

section Graph

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

open Stacks.ProjectiveFromSections Stacks.TwistPullbackPinned Stacks.SectionsToProjectiveSpace
  TopologicalSpace

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {L : X.Modules}
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L] {m : ℕ} {σ : Fin (m + 1) → Γ(L, ⊤)}
  {X' : Scheme.{u}} {p : X' ⟶ X} {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}

/-- The morphism `X' ⟶ ℙᵐ_ℤ` underlying `q`. -/
abbrev gInt (q : X' ⟶ projectiveSpaceOver m (Spec (.of k))) :
    X' ⟶ projectiveSpaceAtUniverse.{u} m :=
  q ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))

/-- The standard chart `D₊(T_j)` of `ℙᵐ_ℤ`. -/
abbrev chartOpen (m : ℕ) (j : Fin (m + 1)) : (projectiveSpaceAtUniverse.{u} m).Opens :=
  Proj.basicOpen (coordGrading.{u} m) (MvPolynomial.X j)

/-- The coordinate ratio `T_i / T_j` as a function on the chart `D₊(T_j)` of `ℙᵐ_ℤ`. -/
abbrev ratioFn (m : ℕ) (j i : Fin (m + 1)) : Γ(projectiveSpaceAtUniverse.{u} m, chartOpen m j) :=
  (Proj.awayToSection (coordGrading.{u} m) (MvPolynomial.X j)).hom (coordFrac j i)

/-- **The graph relation** on `X'` (`σ_i · T_j = σ_j · T_i`): over the chart `q⁻¹ D₊(T_j)` of `X'`,
`p^*σ_i = q^*(T_i / T_j) · p^*σ_j`.  Over `p⁻¹(X ∖ B)` this is the definition of the graph map
(`IsGraphClosure.compat`, `Stacks.ProjectiveSpaceModuli.eq_toProjectiveSpaceOver_iff`,
`resT_pullbackCoordSection_of_le`); both sides are sections of an invertible module over the
integral scheme `X'` which agree on the nonempty open `p⁻¹(X ∖ B)`, hence agree. -/
theorem graph_relation [IsIntegral X'] [IsLocallyNoetherian X'] (hG : IsGraphClosure σ f X' p q)
    (hU : Nonempty (baseFreeOpen σ)) (i j : Fin (m + 1))
    (hη : genericPoint X' ∈ gInt q ⁻¹ᵁ chartOpen m j) :
    resT (gInt q ⁻¹ᵁ chartOpen m j) (pullbackGlobalSections p L (σ i)) =
      (gInt q).appLE (chartOpen m j) (gInt q ⁻¹ᵁ chartOpen m j) le_rfl (ratioFn m j i) •
        resT (gInt q ⁻¹ᵁ chartOpen m j) (pullbackGlobalSections p L (σ j)) := by
  set U := baseFreeOpen σ with hUdef
  let s' : Fin (m + 1) → Γ((Scheme.Modules.pullback U.ι).obj L, ⊤) :=
    fun l => pullbackGlobalSections U.ι L (σ l)
  have hs := generatesStalks_baseFreeOpen σ
  have hφ : graphMap σ f = toProjectiveSpaceOver s' hs (U.ι ≫ f) := rfl
  set gU : U.toScheme ⟶ projectiveSpaceAtUniverse.{u} m :=
    graphMap σ f ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)) with hgU
  have F1 : ∀ k', (nvCover s' k').ι ≫ gU =
      toProjectiveSpaceAtUniverse (chartRatio s' k') (span_range_chartRatio s' k') := fun k' => by
    rw [hgU, hφ]
    exact ι_toProjectiveSpaceOver s' hs (U.ι ≫ f) k'
  have F2 : gU ⁻¹ᵁ chartOpen m j = nvCover s' j :=
    Stacks.AmpleImmersionReduction.preimage_standardChart s' hs (graphMap σ f) F1 j
  have F3 : gU.appLE (chartOpen m j) (nvCover s' j) F2.ge (ratioFn m j i) = ratio s' j i :=
    appLE_coordFrac_chart s' gU j i (F1 j)
  have F4 : nvCover s' j = U.ι ⁻¹ᵁ nvCover σ j :=
    Stacks.RatioPullback.nvOpen_pullbackGlobalSections U.ι L (σ j)
  have F5 : ratio s' j i = U.ι.appLE (nvCover σ j) (nvCover s' j) F4.le (ratio σ j i) := by
    have := Stacks.RatioPullback.resO_ratio_pullbackGlobalSections U.ι L σ j i
      (W := nvCover s' j) le_rfl F4.le
    refine Eq.trans ?_ this
    exact (Functor.map_id_apply _ _ _).symm
  haveI := hG.isIso_over
  set U' : X'.Opens := p ⁻¹ᵁ U with hU'
  set π : U'.toScheme ⟶ U.toScheme := p ∣_ U with hπ
  have hcompat : U'.ι ≫ q = π ≫ graphMap σ f := by
    have h := hG.compat
    rw [← h, IsIso.hom_inv_id_assoc]
  have hπι : π ≫ U.ι = U'.ι ≫ p := morphismRestrict_ι p U
  have hηU' : genericPoint X' ∈ U' := by
    obtain ⟨x⟩ := hU
    refine ((genericPoint_spec X').mem_open_set_iff U'.isOpen).2 ?_
    exact ⟨((inv π) x).1, Set.mem_univ _, ((inv π) x).2⟩
  have hηT : p (genericPoint X') ∈ nvCover σ j := by
    have h1 : gInt q (genericPoint X') ∈ chartOpen m j := hη
    have hx : U'.ι ≫ gInt q = π ≫ gU := by
      simp only [gInt, hgU, ← Category.assoc, hcompat]
    have h2 : π ⟨genericPoint X', hηU'⟩ ∈ gU ⁻¹ᵁ chartOpen m j := by
      have h3 : gU (π ⟨genericPoint X', hηU'⟩) = gInt q (genericPoint X') := by
        calc gU (π ⟨genericPoint X', hηU'⟩) = (π ≫ gU) ⟨genericPoint X', hηU'⟩ :=
              (Scheme.Hom.comp_apply _ _ _).symm
          _ = (U'.ι ≫ gInt q) ⟨genericPoint X', hηU'⟩ := by rw [hx]
          _ = gInt q (genericPoint X') := Scheme.Hom.comp_apply _ _ _
      show gU (π ⟨genericPoint X', hηU'⟩) ∈ chartOpen m j
      rw [h3]; exact h1
    rw [F2, F4] at h2
    have h4 : U.ι (π ⟨genericPoint X', hηU'⟩) = p (genericPoint X') := by
      calc U.ι (π ⟨genericPoint X', hηU'⟩) = (π ≫ U.ι) ⟨genericPoint X', hηU'⟩ :=
            (Scheme.Hom.comp_apply _ _ _).symm
        _ = (U'.ι ≫ p) ⟨genericPoint X', hηU'⟩ := by rw [hπι]
        _ = p (genericPoint X') := Scheme.Hom.comp_apply _ _ _
    rw [← h4]
    exact h2
  set W : X'.Opens := gInt q ⁻¹ᵁ chartOpen m j with hW
  set T : X.Opens := nvCover σ j with hT
  set V : X'.Opens := W ⊓ U' ⊓ p ⁻¹ᵁ T with hV
  have hVW : V ≤ W := inf_le_left.trans inf_le_left
  have hVU' : V ≤ U' := inf_le_left.trans inf_le_right
  have hVT : V ≤ p ⁻¹ᵁ T := inf_le_right
  have hηV : genericPoint X' ∈ V := ⟨⟨hη, hηU'⟩, hηT⟩
  have ha : resT V (pullbackGlobalSections p L (σ i)) =
      resO hVT (p.app T (ratio σ j i)) • resT V (pullbackGlobalSections p L (σ j)) := by
    have h1 := congrArg (pullbackSectionOn p L T) (ratio_smul σ j i)
    rw [pullbackSectionOn_smul, pullbackGlobalSections_res, pullbackGlobalSections_res] at h1
    have h2 := congrArg (resM (L := (Scheme.Modules.pullback p).obj L) hVT) h1
    rw [resM_smul] at h2
    have e1 := resM_resT (L := (Scheme.Modules.pullback p).obj L) hVT (pullbackGlobalSections p L (σ i))
    have e2 := resM_resT (L := (Scheme.Modules.pullback p).obj L) hVT (pullbackGlobalSections p L (σ j))
    rw [← e1, ← e2]
    exact h2.symm
  have hb : resO hVW ((gInt q).appLE (chartOpen m j) W le_rfl (ratioFn m j i)) =
      resO hVT (p.app T (ratio σ j i)) := by
    refine topIso_inv_injective V ?_
    have l1 := topIso_inv_appLE_res (gInt q) (chartOpen m j) W V hVW le_rfl (ratioFn m j i)
    have l2 := topIso_inv_appLE_res p T (p ⁻¹ᵁ T) V hVT le_rfl (ratio σ j i)
    have l2' : p.appLE T (p ⁻¹ᵁ T) le_rfl (ratio σ j i) = p.app T (ratio σ j i) := by
      rw [Scheme.Hom.appLE_eq_app]
    rw [l2'] at l2
    show V.topIso.inv (X'.presheaf.map (homOfLE hVW).op _) = V.topIso.inv (X'.presheaf.map (homOfLE hVT).op _)
    rw [l1, l2]
    have hx : U'.ι ≫ gInt q = π ≫ gU := by
      simp only [gInt, hgU, ← Category.assoc, hcompat]
    have hVsub : V.ι = X'.homOfLE hVU' ≫ U'.ι := (Scheme.homOfLE_ι X' hVU').symm
    set Vh : V.toScheme ⟶ U.toScheme := X'.homOfLE hVU' ≫ π with hVh
    have e1 : V.ι ≫ gInt q = Vh ≫ gU := by
      rw [hVsub, Category.assoc, hx, hVh, Category.assoc]
    have e2 : V.ι ≫ p = Vh ≫ U.ι := by
      rw [hVsub, Category.assoc, ← hπι, hVh, Category.assoc]
    have eB : (⊤ : V.toScheme.Opens) ≤ Vh ⁻¹ᵁ nvCover s' j := fun y _ => by
      show Vh y ∈ nvCover s' j
      rw [F4]
      show U.ι (Vh y) ∈ T
      have h5 : U.ι (Vh y) = p (V.ι y) := by
        calc U.ι (Vh y) = (Vh ≫ U.ι) y := (Scheme.Hom.comp_apply _ _ _).symm
          _ = (V.ι ≫ p) y := by rw [e2]
          _ = p (V.ι y) := Scheme.Hom.comp_apply _ _ _
      rw [h5]
      exact hVT y.2
    rw [appLE_congr_hom e1 (chartOpen m j) ⊤ _ (fun y hy => F2.ge (eB hy))]
    rw [appLE_congr_hom e2 T ⊤ _ (fun y hy => F4.le (eB hy))]
    have c1 := ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_comp_appLE Vh gU (chartOpen m j) (nvCover s' j) ⊤ F2.ge eB) (ratioFn m j i)
    have c2 := ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_comp_appLE Vh U.ι T (nvCover s' j) ⊤ F4.le eB) (ratio σ j i)
    rw [ConcreteCategory.comp_apply] at c1 c2
    rw [← c1, ← c2, F3, F5]
  refine eq_of_resM_eq_of_generic _ hVW hηV ?_
  refine (resM_resT (L := (Scheme.Modules.pullback p).obj L) hVW _).trans ?_
  refine Eq.trans ?_ (resM_smul (L := (Scheme.Modules.pullback p).obj L) hVW _ _).symm
  rw [resM_resT (L := (Scheme.Modules.pullback p).obj L) hVW, hb, ha]


end Graph

end KLOS.Ji

end
