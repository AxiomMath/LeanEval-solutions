module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Nodes.CMSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Nodes.CMProps

set_option maxSynthPendingDepth 3

/-!
# The component model (book 10.1.15): assembly
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Bertini.CM

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {K : Type u} [Field K] [Algebra k K] {L : X.Modules} [IsInvertibleModule X L]

/-- The `K`-linear system on the component spanned by the pullbacks of the members of `V`. -/
def cW (C : Set (XK f K)) (hC : IsClosed C) (V : LinSys f L) :
    LinSys (compHom C hC) (compModule C hC L) :=
  Submodule.span K (Set.range fun s : V => cmap C hC L (s : Stacks.Bertini.globalSections k f L))

/-- The member `c s ∈ cW` attached to `s ∈ V`. -/
def cOf (C : Set (XK f K)) (hC : IsClosed C) (V : LinSys f L) (s : V) : cW C hC V :=
  ⟨cmap C hC L (s : Stacks.Bertini.globalSections k f L), Submodule.subset_span ⟨s, rfl⟩⟩

theorem cW_isMobile [Algebra.IsAlgebraic k K] [IsIntegral X] [LocallyOfFiniteType f]
    (C : Set (XK f K)) (hC : C ∈ irreducibleComponents (XK f K)) (V : LinSys f L)
    (hV : IsMobile V) (hη : ∃ t ∈ V, genericPoint X ∉ zeroLocus L (t : Γ(L, ⊤))) :
    haveI := compSub_isIntegral C hC
    IsMobile (cW C (isClosed_of_mem C hC) V) := by
  classical
  obtain ⟨t, htV, htη⟩ := hη
  intro y
  have hle := coheight_compToX_le C hC y.1 y.2
  set x := (compToX C (isClosed_of_mem C hC)).base y.1 with hx
  have hx0 : ∃ s ∈ V, x ∉ zeroLocus L (s : Γ(L, ⊤)) := by
    have hcases : Order.coheight x = 0 ∨ Order.coheight x = 1 := by
      by_cases h0 : Order.coheight x = 0
      · exact Or.inl h0
      · right
        have : 1 ≤ Order.coheight x := ENat.one_le_iff_ne_zero.2 h0
        exact le_antisymm hle this
    rcases hcases with h | h
    · have hmax : IsMax x := Order.coheight_eq_zero.1 h
      have h1 : (genericPoint X) ⤳ x := genericPoint_specializes x
      have h2 : x ⤳ genericPoint X :=
        Scheme.le_iff_specializes.1 (hmax (Scheme.le_iff_specializes.2 h1))
      have hxη : x = genericPoint X := (h2.antisymm h1).eq
      exact ⟨t, htV, by rw [hxη]; exact htη⟩
    · obtain ⟨s, hs, hxs⟩ := hV ⟨x, h⟩
      exact ⟨s, hs, hxs⟩
  obtain ⟨s, hsV, hxs⟩ := hx0
  refine ⟨cmap C (isClosed_of_mem C hC) L s, Submodule.subset_span ⟨⟨s, hsV⟩, rfl⟩, ?_⟩
  rw [zeroLocus_cmap]
  exact hxs

theorem res_pullbackGlobalSections {X Y : Scheme.{u}} (h : Y ⟶ X) (M : X.Modules) (V : Y.Opens)
    (hle : V ≤ h ⁻¹ᵁ ⊤) (a : Γ(M, ⊤)) :
    ((Scheme.Modules.pullback h).obj M).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
        (pullbackGlobalSections h M a) =
      pullbackSectionHom h M ⊤ V hle a := by
  set N := (Scheme.Modules.pullback h).obj M with hN
  set y : Γ(N, h ⁻¹ᵁ ⊤) := ((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app M).app ⊤ a
    with hy
  have h1 : pullbackGlobalSections h M a =
      N.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ h ⁻¹ᵁ ⊤)).op y := by
    exact PresheafOfModules.congr_map_apply _ (Subsingleton.elim _ _) _
  have h2 : pullbackSectionHom h M ⊤ V hle a =
      N.presheaf.map (homOfLE hle).op y := by
    exact (pullbackSectionHom_apply h M ⊤ V hle a).trans rfl
  rw [h1, h2]
  have := (PresheafOfModules.map_comp_apply N.val (homOfLE (le_top : (⊤ : Y.Opens) ≤ h ⁻¹ᵁ ⊤)).op (homOfLE (le_top : V ≤ (⊤ : Y.Opens))).op y).symm
  refine this.trans ?_
  exact PresheafOfModules.congr_map_apply _ (Subsingleton.elim _ _) _

theorem compToX_appTop_algebraMap (C : Set (XK f K)) (hC : IsClosed C) (a : k) :
    (compToX C hC).appTop.hom (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom a)) =
      (compHom C hC).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom (algebraMap k K a)) := by
  have cond : compToX C hC ≫ f = compHom C hC ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    simp only [compToX, compHom, Category.assoc]
    rw [pullback.condition]
  have key : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop ≫ (compToX C hC).appTop =
      CommRingCat.ofHom (algebraMap k K) ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (compHom C hC).appTop := by
    rw [← Scheme.Hom.comp_appTop, cond, Scheme.Hom.comp_appTop,
      ← Category.assoc, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality]
  exact (congrArg (fun g => g.hom a) key).symm.symm

theorem cW_imageDimGE [Algebra.IsAlgebraic k K] [IsIntegral X] [LocallyOfFiniteType f]
    (C : Set (XK f K)) (hC : C ∈ irreducibleComponents (XK f K)) (V : LinSys f L)
    (hdim : ImageDimGE 2 V) :
    haveI := compSub_isIntegral C hC
    ImageDimGE 2 (cW C (isClosed_of_mem C hC) V) := by
  classical
  haveI := compSub_isIntegral C hC
  have hCc := isClosed_of_mem C hC
  letI := KLOS.functionFieldAlgebra f
  obtain ⟨t, htV, htη, U, hU, s, hsV, g, hg, hind⟩ := hdim
  have hgp := compToX_genericPoint (f := f) (K := K) C hC
  haveI : IsDominant (compToX C hCc) :=
    ((tfae_isDominant_of_isIntegral (compToX C hCc)).out 1 2).mpr hgp
  have hU' : genericPoint (compSub C hCc) ∈ (compToX C hCc) ⁻¹ᵁ U := by
    show (compToX C hCc).base _ ∈ U
    rw [hgp]; exact hU
  refine ⟨cOf C hCc V ⟨t, htV⟩, ?_, ?_, (compToX C hCc) ⁻¹ᵁ U, hU',
    fun i => cmap C hCc L (s i), fun i => Submodule.subset_span ⟨⟨s i, hsV i⟩, rfl⟩,
    fun i => (compToX C hCc).appLE U _ le_rfl (g i), ?_, ?_⟩
  · exact (cOf C hCc V ⟨t, htV⟩).2
  · show genericPoint _ ∉ zeroLocus _ (cmap C hCc L t)
    rw [zeroLocus_cmap, Set.mem_preimage, hgp]
    exact htη
  · intro i
    have hle : (compToX C hCc) ⁻¹ᵁ U ≤ (compToX C hCc) ⁻¹ᵁ ⊤ := fun _ _ => trivial
    show (compToX C hCc).appLE U _ le_rfl (g i) •
      (compModule C hCc L).presheaf.map (homOfLE (le_top : (compToX C hCc) ⁻¹ᵁ U ≤ ⊤)).op
        (pullbackGlobalSections (compToX C hCc) L (t : Γ(L, ⊤))) =
      (compModule C hCc L).presheaf.map (homOfLE (le_top : (compToX C hCc) ⁻¹ᵁ U ≤ ⊤)).op
        (pullbackGlobalSections (compToX C hCc) L (s i))
    erw [res_pullbackGlobalSections _ _ _ hle, res_pullbackGlobalSections _ _ _ hle]
    have h1 := congrArg (pullbackSectionHom (compToX C hCc) L U ((compToX C hCc) ⁻¹ᵁ U) le_rfl)
      (hg i)
    rw [pullbackSectionHom_smul] at h1
    erw [pullbackSectionHom_map _ _ _ _ le_top _ le_rfl hle, pullbackSectionHom_map _ _ _ _ le_top _ le_rfl hle] at h1
    exact h1
  · letI := KLOS.functionFieldAlgebra (compHom C hCc)
    letI kalg : Algebra k (compSub C hCc).functionField :=
      ((algebraMap K (compSub C hCc).functionField).comp (algebraMap k K)).toAlgebra
    haveI : IsScalarTower k K (compSub C hCc).functionField :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : Nonempty U := ⟨⟨_, hU⟩⟩
    haveI : Nonempty ((compToX C hCc) ⁻¹ᵁ U) := ⟨⟨_, hU'⟩⟩
    have hφ : ∀ x : Γ(X, U), dominantFunctionFieldMap (compToX C hCc)
        (X.presheaf.germ U (genericPoint X) hU x) =
        (compSub C hCc).presheaf.germ ((compToX C hCc) ⁻¹ᵁ U) (genericPoint (compSub C hCc)) hU'
          ((compToX C hCc).appLE U _ le_rfl x) := fun x =>
      dominantFunctionFieldMap_germToFunctionField_of_mem (compToX C hCc)
        (genericPoint (compSub C hCc)) U (by rw [hgp]; exact hU) _ hU' le_rfl x
    have hcomm : ∀ a : k, dominantFunctionFieldMap (compToX C hCc)
        (algebraMap k X.functionField a) = algebraMap k (compSub C hCc).functionField a := by
      intro a
      haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
      haveI : Nonempty (⊤ : (compSub C hCc).Opens) :=
        ⟨⟨genericPoint (compSub C hCc), trivial⟩⟩
      have h3 := dominantFunctionFieldMap_germToFunctionField_of_mem (compToX C hCc)
        (genericPoint (compSub C hCc)) ⊤ trivial ⊤ trivial le_top
        (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom a))
      have h4 := compToX_appTop_algebraMap (f := f) (K := K) C hCc a
      refine h3.trans ?_
      have happ : (compToX C hCc).appLE (⊤ : X.Opens) (⊤ : (compSub C hCc).Opens) (by simp) =
          (compToX C hCc).appTop := Scheme.Hom.appLE_eq_app _
      rw [happ]
      show (compSub C hCc).germToFunctionField ⊤ ((compToX C hCc).appTop.hom _) = _
      rw [h4]
      rfl
    let ψ : X.functionField →ₐ[k] (compSub C hCc).functionField :=
      { dominantFunctionFieldMap (compToX C hCc) with commutes' := hcomm }
    have h1 := hind.map' (f := ψ) ψ.toRingHom.injective
    have h2 : (ψ ∘ fun i => (X.presheaf.germ U (genericPoint X) hU) (g i)) = fun i =>
        (compSub C hCc).presheaf.germ ((compToX C hCc) ⁻¹ᵁ U) (genericPoint (compSub C hCc)) hU'
          ((compToX C hCc).appLE U _ le_rfl (g i)) := funext fun i => hφ _
    rw [h2] at h1
    exact h1.extendScalars K
