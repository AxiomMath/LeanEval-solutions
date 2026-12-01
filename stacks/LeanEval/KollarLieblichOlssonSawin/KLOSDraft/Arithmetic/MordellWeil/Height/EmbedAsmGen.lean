module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedMult9

set_option maxSynthPendingDepth 3

/-!
# Eventual surjectivity of multiplication by a generating system of `L^E` (node `HT-3`)

Generalises `EmbedMult.exists_sum_smul` (which produced some generating system) to a given
generating family `F` of `Γ(L^{⊗ E})`.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace KLOS.MordellWeil.Height.EmbedMult

universe u v

variable {X : Scheme.{u}} {k : Type u} [Field k]

attribute [local instance] Stacks.SheafOfModules.monoidalCategory
  Stacks.SheafOfModules.monoidalPreadditive Stacks.SheafOfModules.braidedCategory

open TopologicalSpace Opposite in
theorem genA (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (E : ℕ)
    {κ : Type u} (F : κ → Γ(Stacks.Ample.tensorPowModule X L (E : ℤ), ⊤))
    (hF : Stacks.ProjectiveFromSections.GeneratesStalks F) :
    ∃ π : (SheafOfModules.free (R := X.ringCatSheaf) (κ) : X.Modules) ⟶ TP L E,
      Epi π ∧ ∀ i : κ, CategoryTheory.Limits.Sigma.ι (fun _ : κ => 𝟙_ (MC X)) i ≫ π =
        Phi L E (F i) := by
  let M := Stacks.Ample.tensorPowModule X L (E : ℤ)
  let e := Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X L (E : ℤ)
  let s : κ → (Stacks.NonvanishingSpelling.toSheafOfModules X M).sections :=
    fun i => (Stacks.NonvanishingSpelling.sectionsEquiv X M).symm (F i)
  have hspan := (Stacks.StalkwiseGeneration.generatesStalks_iff_span_eq_top F).1 hF
  have hepi : Epi ((Stacks.NonvanishingSpelling.toSheafOfModules X M).freeHomEquiv.symm s) := by
    rw [AlgebraicGeometry.generates_iff_stalkwise_generates]
    intro x
    have hev : ∀ i, (s i).eval (op ⊤) = F i := fun i =>
      (Stacks.NonvanishingSpelling.sectionsEquiv X M).apply_symm_apply _
    simp only [hev]
    exact hspan x
  have hι : ∀ i, CategoryTheory.Limits.Sigma.ι (fun _ : κ => 𝟙_ (MC X)) i ≫
      (Stacks.NonvanishingSpelling.toSheafOfModules X M).freeHomEquiv.symm s =
      (Stacks.NonvanishingSpelling.toSheafOfModules X M).unitHomEquiv.symm (s i) := by
    intro i
    have h1 := congrFun ((Stacks.NonvanishingSpelling.toSheafOfModules X M).freeHomEquiv.apply_symm_apply s) i
    have h2 : (Stacks.NonvanishingSpelling.toSheafOfModules X M).unitHomEquiv
        (SheafOfModules.ιFree i ≫ (Stacks.NonvanishingSpelling.toSheafOfModules X M).freeHomEquiv.symm s) = s i := h1
    exact ((Stacks.NonvanishingSpelling.toSheafOfModules X M).unitHomEquiv.eq_symm_apply).2 h2
  refine ⟨(Stacks.NonvanishingSpelling.toSheafOfModules X M).freeHomEquiv.symm s ≫ e.inv, ?_, ?_⟩
  · haveI : IsIso e.inv := inferInstance
    exact @epi_comp _ _ _ _ _ _ hepi _ (@IsIso.epi_of_iso _ _ _ _ e.inv this)
  · intro i
    erw [← Category.assoc, hι i]
    apply (EE (TP L E)).injective
    have h1 := EE_comp (X := X) (F := M) (G := TP L E)
      ((Stacks.NonvanishingSpelling.toSheafOfModules X M).unitHomEquiv.symm (s i)) e.inv
    have h2 : EE M ((Stacks.NonvanishingSpelling.toSheafOfModules X M).unitHomEquiv.symm (s i)) =
        F i := by
      have : EE M ((Stacks.NonvanishingSpelling.toSheafOfModules X M).unitHomEquiv.symm (s i)) =
          (s i).eval (op ⊤) := by
        show (Stacks.SectionRingGeometric.sectionsEquivObj Limits.isTerminalTop M.val)
          ((SheafOfModules.unitHomEquiv M)
            ((Stacks.NonvanishingSpelling.toSheafOfModules X M).unitHomEquiv.symm (s i))) = _
        erw [Equiv.apply_symm_apply]
        rfl
      rw [this]
      exact (Stacks.NonvanishingSpelling.sectionsEquiv X M).apply_symm_apply _
    rw [EE_Phi]
    refine h1.trans ?_
    exact congrArg _ h2

theorem epi_step' (f : X ⟶ Spec (.of k)) [IsProper f] (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L]
    (hL : Stacks.Ample.IsAmple X L) (M : X.Modules) [M.IsCoherent] (I : Type u) [Finite I]
    (π : Stacks.AmpleGlobalGeneration.freeModule X I ⟶ M) (hπ : Epi π) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Epi
      (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj
        (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf
          (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L (n : ℤ)) ⋙
        AlgebraicGeometry.moduleGlobalSections X).map π) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hL' : Scheme.Modules.IsAmple X L := Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple X L hL
  have hS := shortExact_kernelSequence_of_epi π hπ
  have hfree : (Stacks.AmpleGlobalGeneration.freeModule X I).IsCoherent :=
    isCoherent_free_of_finite' I
  have hfree' : (SheafOfModules.free (R := X.ringCatSheaf) I).IsCoherent := hfree
  have hK : (CategoryTheory.Limits.kernel π).IsCoherent :=
    AlgebraicGeometry.CoherentAbelian.isCoherent_kernel _
  obtain ⟨n₀, hn₀⟩ := Scheme.Modules.hasEventualTwistCohomologyVanishing_of_isAmple L f hL' _ hK
  refine ⟨n₀, fun n hn => ?_⟩
  have hvan := hn₀ n 1 hn Nat.one_pos
  have := Stacks.Cohomology.AmpleH1.epi_globalSections_map_tensorLeft_g X
    (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf
          (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L (n : ℤ)) hS hvan
  exact this

theorem genB (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L) (E : ℕ)
    {κ : Type u} [Fintype κ] (F : κ → Γ(Stacks.Ample.tensorPowModule X L (E : ℤ), ⊤))
    (hF : Stacks.ProjectiveFromSections.GeneratesStalks F) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ t : Sec L (n + E),
      ∃ v : κ → Sec L n, t = ∑ i, smul L (v i) (Phi L E (F i)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨π, hπe, hπι⟩ := genA L E F hF
  haveI hinv : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (TP L E) :=
    inferInstance
  haveI hTPc : (show X.Modules from TP L E).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X (TP L E)
  obtain ⟨n₀, hn₀⟩ := epi_step' f L hL (TP L E) κ π hπe
  classical
  refine ⟨n₀, fun n hn t => ?_⟩
  have hepi : Epi (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj
        (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf
          (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L (n : ℤ)) ⋙
        AlgebraicGeometry.moduleGlobalSections X).map
        (π : Stacks.AmpleGlobalGeneration.freeModule X κ ⟶ TP L E)) := hn₀ n hn
  have hepi' : Epi ((tl (TP L n) ⋙ AlgebraicGeometry.moduleGlobalSections X).map
      (π : SheafOfModules.free κ ⟶ TP L E)) := hepi
  let S := Stacks.SheafOfModules.Invertible.tensorPowerSystem X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L
  obtain ⟨x, hx⟩ := exists_lift_whiskerLeft (TP L n) (TP L E) (SheafOfModules.free κ) π hepi'
    (t ≫ (S.mulIso n E).inv)
  obtain ⟨v, hv⟩ := exists_sum_secTensor (C := MC X) (I := κ) (P := TP L n) (M := TP L E)
    (fun i => Phi L E (F i)) π hπι x
  refine ⟨v, ?_⟩
  calc t = (t ≫ (S.mulIso n E).inv) ≫ (S.mulIso n E).hom := by simp
    _ = (x ≫ (TP L n ◁ π)) ≫ (S.mulIso n E).hom := congrArg (fun w => w ≫ (S.mulIso n E).hom) hx.symm
    _ = (∑ i, secTensor (v i) (Phi L E (F i))) ≫ (S.mulIso n E).hom := congrArg (fun w => w ≫ (S.mulIso n E).hom) hv
    _ = ∑ i, smul L (v i) (Phi L E (F i)) := by
        rw [Preadditive.sum_comp]
        rfl

/-- **EXTERNAL (Serre vanishing for a generating system).**  Let `L` be ample on a proper `k`-scheme `X`
and let `F_j ∈ Γ(X, L^{⊗ E})` (`j` in a finite set) generate `L^{⊗ E}`.  Then for `n ≫ 0` the
multiplication map `⊕_j Γ(L^n) → Γ(L^{n+E})`, `(v_j) ↦ Σ v_j F_j` is onto: the kernel `K` of
`𝒪^{κ} → L^E` is coherent, `H¹(K ⊗ L^n) = 0` for `n ≫ 0` (ample), so `Γ(L^n)^κ → Γ(L^{n+E})` is onto.
Proof: copy `epi_step` / `exists_sum_smul` of `EmbedMult3.lean` replacing the chosen generating
sections `σ` by `F` (from `GeneratesStalks F` build `M.GeneratingSections`, e.g. via
`Stacks.StalkwiseGeneration`). -/
theorem exists_piece_le_sum_generating (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L) (E : ℕ)
    {κ : Type v} [Fintype κ] (F : κ → Γ(Stacks.Ample.tensorPowModule X L (E : ℤ), ⊤))
    (hF : Stacks.ProjectiveFromSections.GeneratesStalks F) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ y ∈ piece L (n + E),
      ∃ v : κ → GR L, (∀ j, v j ∈ piece L n) ∧
        y = ∑ j, v j * DirectSum.of (fun n : ℕ => Sec L n) E (Phi L E (F j)) := by
  classical
  let eqv : ULift.{u} (Fin (Fintype.card κ)) ≃ κ :=
    Equiv.ulift.trans (Fintype.equivFin κ).symm
  let F' : ULift.{u} (Fin (Fintype.card κ)) → Γ(Stacks.Ample.tensorPowModule X L (E : ℤ), ⊤) :=
    fun j => F (eqv j)
  have hF' : Stacks.ProjectiveFromSections.GeneratesStalks F' := by
    rw [Stacks.StalkwiseGeneration.generatesStalks_iff_span_eq_top] at hF ⊢
    intro x
    have : (Set.range fun i => ((Stacks.Ample.tensorPowModule X L (E : ℤ)).presheaf.Γgerm x).hom (F' i)) =
        Set.range fun i => ((Stacks.Ample.tensorPowModule X L (E : ℤ)).presheaf.Γgerm x).hom (F i) := by
      ext z
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨eqv j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨eqv.symm j, by simp [F']⟩
    rw [this]
    exact hF x
  obtain ⟨n₀, hn₀⟩ := genB f L hL E F' hF'
  refine ⟨n₀, fun n hn y hy => ?_⟩
  obtain ⟨t, rfl⟩ := hy
  obtain ⟨v', hv'⟩ := hn₀ n hn t
  refine ⟨fun j => DirectSum.of (fun n : ℕ => Sec L n) n (v' (eqv.symm j)), fun j => of_mem_piece L n _, ?_⟩
  rw [hv', map_sum]
  rw [← Equiv.sum_comp eqv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [of_smul]
  simp [F']

end KLOS.MordellWeil.Height.EmbedMult

end
