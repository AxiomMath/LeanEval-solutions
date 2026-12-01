module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.Cut
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.GeomIrrNPVar
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Geom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.CurveFacts

set_option maxSynthPendingDepth 3

/-!
# Glue for `bertini_ci_A`: `NPVar` from geometric irreducibility and normality
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- A closed subscheme `I.subscheme` of an `NPVar` which is normal and geometrically irreducible
over `k` is an `NPVar` (char `0`: `k` is algebraically closed in the function field). -/
theorem npvar_of_good (hX : NPVar X k f) (I : X.IdealSheafData)
    (hGI : GeometricallyIrreducible (I.subschemeι ≫ f)) (hN : IsNormal I.subscheme) :
    NPVar I.subscheme k (I.subschemeι ≫ f) := by
  haveI := hX.charZero
  haveI : IrreducibleSpace I.subscheme :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton (I.subschemeι ≫ f)
  have hnorm : IsNormalScheme I.subscheme := isNormalScheme_of_isNormal _
  refine ⟨hX.charZero, inferInstance, hnorm, ?_, ?_⟩
  · obtain ⟨n, i, hi, hf⟩ := hX.proj
    refine ⟨n, I.subschemeι ≫ i, ?_, ?_⟩
    · haveI := hi; infer_instance
    · rw [hf, Category.assoc]
  · haveI : ∀ x : I.subscheme, IsDomain (I.subscheme.presheaf.stalk x) := fun x => (hnorm x).1
    haveI : IsReduced I.subscheme := isReduced_of_isReduced_stalk _
    haveI : IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
    have hξ : IsGenericPoint (genericPoint I.subscheme) Set.univ := genericPoint_spec _
    have tfae := geometricallyIrreducible_tfae_functionField k I.subscheme (I.subschemeι ≫ f)
      (genericPoint I.subscheme) hξ
    letI : Algebra k (I.subscheme.residueField (genericPoint I.subscheme)) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (I.subschemeι ≫ f).appTop ≫
        I.subscheme.Γevaluation (genericPoint I.subscheme)).hom.toAlgebra
    have hsc := (tfae.out 1 3).1 hGI
    intro a ha
    letI := functionFieldAlgebra (I.subschemeι ≫ f)
    let φ : I.subscheme.functionField →ₐ[k] I.subscheme.residueField (genericPoint I.subscheme) :=
      { (I.subscheme.residue (genericPoint I.subscheme)).hom with
        commutes' := fun c => by
          show (I.subscheme.residue (genericPoint I.subscheme)).hom
              ((I.subscheme.presheaf.germ ⊤ (genericPoint I.subscheme) trivial).hom
                ((I.subschemeι ≫ f).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c))) = _
          rfl }
    have hinj : Function.Injective φ := (I.subscheme.residue (genericPoint I.subscheme)).hom.injective
    have halg : IsAlgebraic k (φ a) := (isAlgebraic_algHom_iff φ hinj).2 ha
    have hsep : (φ a) ∈ separableClosure k (I.subscheme.residueField (genericPoint I.subscheme)) :=
      mem_separableClosure_iff.2 (PerfectField.separable_of_irreducible (minpoly.irreducible halg.isIntegral))
    rw [hsc] at hsep
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 hsep
    exact ⟨c, hinj (by rw [← hc]; exact (φ.commutes c).symm)⟩

/-- An isomorphism of modules induces a `k`-linear isomorphism of global sections. -/
def sectionsEquiv {M N : X.Modules} (θ : M ≅ N) :
    Stacks.Bertini.globalSections k f M ≃ₗ[k] Stacks.Bertini.globalSections k f N where
  toFun x := θ.hom.app ⊤ (x : Γ(M, ⊤))
  invFun x := θ.inv.app ⊤ (x : Γ(N, ⊤))
  map_add' x y := map_add (ConcreteCategory.hom (θ.hom.app ⊤)) _ _
  map_smul' c x := by
    exact Scheme.Modules.Hom.app_smul θ.hom (Stacks.Bertini.baseRingHom k f c) x
  left_inv x := GProofs.app_inv_app θ (⊤ : X.Opens) x
  right_inv x := GProofs.app_app_inv θ (⊤ : X.Opens) x

/-- Sections vanishing on the empty closed set are all sections. -/
theorem vanishingSections_vanishingIdeal_empty [IsProper f] (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (m : ℤ) :
    Stacks.SectionsVanishingOnSubscheme.vanishingSections k f
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨closure (∅ : Set X), isClosed_closure⟩ : TopologicalSpace.Closeds X)) L m = ⊤ := by
  have hb : (⟨closure (∅ : Set X), isClosed_closure⟩ : TopologicalSpace.Closeds X) = ⊥ := by
    ext; simp
  rw [hb, Scheme.IdealSheafData.vanishingIdeal_bot]
  ext s
  simp only [Submodule.mem_top, iff_true]
  have h := (Stacks.Divisors.pullbackGlobalSections_eq_zero_iff_le_ker
    (Stacks.Ample.tensorPowModule X L m) (s : Γ(Stacks.Ample.tensorPowModule X L m, ⊤))
    (⊤ : X.IdealSheafData).subschemeι).2 (by
      rw [Scheme.IdealSheafData.ker_subschemeι]; exact le_top)
  exact (Stacks.SectionsVanishingOnSubscheme.mem_vanishingSections_iff k f _ L m s).2 h

theorem tupleIdeal_iso {M N : X.Modules} (θ : M ≅ N) {e : ℕ} (s : Fin e → Γ(M, ⊤)) :
    Bertini.Tuple.tupleIdeal N (fun i => θ.hom.app ⊤ (s i)) =
      cutUpTo ⊥ (fun _ : Fin e => M) s e := by
  rw [cutUpTo_full, bot_sup_eq]
  unfold Bertini.Tuple.tupleIdeal
  congr 1
  funext i
  exact GProofs.zeroSchemeOfSection_iso θ (s i)

theorem cut_iso {M N : X.Modules} (θ : M ≅ N) {e : ℕ} (s : Fin e → Γ(M, ⊤)) :
    Bertini.cut ⊥ (fun _ : Fin e => N) (fun i => θ.hom.app ⊤ (s i)) =
      cutUpTo ⊥ (fun _ : Fin e => M) s e := by
  rw [← tupleIdeal_iso θ s]
  simp [Bertini.cut, Bertini.Tuple.tupleIdeal]

theorem isNormal_of_isIso' {W : Scheme.{u}} (g : W ⟶ X) [IsIso g] [IsNormal X] : IsNormal W := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · let e := (asIso (g.stalkMap x)).commRingCatIsoToRingEquiv
    exact e.symm.toMulEquiv.isDomain _
  · let e := (asIso (g.stalkMap x)).commRingCatIsoToRingEquiv
    haveI := IsNormal.stalk_isDomain (X := X) (g x)
    haveI := IsNormal.stalk_normal (X := X) (g x)
    exact (IsIntegrallyClosed.of_equiv e)

theorem support_cutUpTo_full (W : X.IdealSheafData) {e : ℕ} (L : X.Modules)
    (s : Fin e → Γ(L, ⊤)) :
    ((cutUpTo W (fun _ : Fin e => L) s e).support : Set X) =
      (W.support : Set X) ∩ ⋂ i, KLOS.Bertini.zeroLocus L (s i) := by
  rw [cutUpTo_full, Scheme.IdealSheafData.support_sup]
  have := Bertini.Tuple.support_tupleIdeal L s
  simp only [TopologicalSpace.Closeds.coe_inf]
  rw [← this]
  rfl


theorem dim_mono' {Y : Type*} [TopologicalSpace Y] (A C : Set Y) (h : A ⊆ C) :
    topologicalKrullDim A ≤ topologicalKrullDim C := by
  refine Topology.IsInducing.topologicalKrullDim_le (f := Set.inclusion h) ?_
  refine Topology.IsInducing.of_comp (continuous_inclusion h) continuous_subtype_val ?_
  exact Topology.IsInducing.subtypeVal

/-- A closed subset of a noetherian scheme of Krull dimension `≤ 0` is finite. -/
theorem finite_of_dim_le_zero [TopologicalSpace.NoetherianSpace X] (C : Set X) (hC : IsClosed C)
    (hd : topologicalKrullDim C ≤ 0) : C.Finite := by
  obtain ⟨S, hSf, hScl, hSirr, hCS⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hC
  have hsing : ∀ t ∈ S, ∃ g, t = {g} := by
    intro t ht
    have hg := (hSirr t ht).genericPoint_closure_eq
    rw [(hScl t ht).closure_eq] at hg
    obtain ⟨g, hg⟩ : ∃ g, closure ({g} : Set X) = t := ⟨_, hg⟩
    have htC : t ⊆ C := hCS ▸ Set.subset_sUnion_of_mem ht
    have h1 : topologicalKrullDim (closure ({g} : Set X)) ≤ 0 :=
      (dim_mono' _ C (hg ▸ htC)).trans hd
    have h2 := topologicalKrullDim_closure_singleton_eq_height g
    rw [h2] at h1
    have h3 : height g = 0 := by
      have : (height g : ℕ∞) ≤ 0 := by exact_mod_cast h1
      exact le_antisymm this zero_le
    have h4 : IsClosed ({g} : Set X) :=
      (isMin_iff_isClosed_singleton g).mp (Order.height_eq_zero.mp h3)
    exact ⟨g, by rw [← hg, h4.closure_eq]⟩
  rw [hCS]
  refine hSf.sUnion fun t ht => ?_
  obtain ⟨g, rfl⟩ := hsing t ht
  exact Set.finite_singleton g

theorem dim_integralComponentAt_eq (c : X) :
    topologicalKrullDim (Stacks.Chow.integralComponentAt c).subscheme = ((height c : ℕ∞) : WithBot ℕ∞) := by
  have h := topologicalKrullDim_closure_singleton_eq_height c
  have h2 := Stacks.AlgebraicGeometry.ComponentDegrees.topologicalKrullDim_range_eq
    (Stacks.Chow.integralComponentAt c).subschemeι
  rw [Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt, h] at h2
  exact h2.symm


theorem support_cutUpTo_coe (W : X.IdealSheafData) {e : ℕ} (M : Fin e → X.Modules)
    (t : ∀ j, Γ(M j, ⊤)) (j : ℕ) (x : X) (hW : x ∈ (W.support : Set X))
    (hl : ∀ l : Fin e, (l : ℕ) < j → x ∈ (Stacks.Chow.zeroSchemeOfSection X (M l) (t l)).support) :
    x ∈ ((cutUpTo W M t j).support : Set X) := by
  unfold cutUpTo
  rw [Scheme.IdealSheafData.support_sup, Scheme.IdealSheafData.support_iSup]
  refine ⟨hW, ?_⟩
  simp only [Scheme.IdealSheafData.support_iSup, TopologicalSpace.Closeds.coe_iInf,
    Set.mem_iInter]
  intro l hlj
  exact hl l hlj

end KLOS

end
