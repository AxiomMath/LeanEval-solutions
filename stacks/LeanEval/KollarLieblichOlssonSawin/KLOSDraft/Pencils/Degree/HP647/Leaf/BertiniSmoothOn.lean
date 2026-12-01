module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Smooth
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Open
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Inst
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.SmoothLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.SmoothOff

set_option maxSynthPendingDepth 3

/-!
# Generic smoothness of members of a linear system, on an open set where it is base point free

`smooth_general_on`: `X` locally of finite type over `k` of characteristic `0`, `V ⊆ Γ(X, L)` a
finite-dimensional linear system, `O ⊆ X` open, contained in the smooth locus of `X`, on which `V`
is base point free.  Then for general `s ∈ V`, the zero scheme `Z(s)` is smooth over `k` at every
point lying over `O`.  (This is `KLOS.Bertini.S16.smooth_general_at` with `V` an arbitrary
subspace instead of the vanishing system `V_n(W)`, `Z = X`.)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme Stacks.ProjectiveFromSections KLOS.Bertini

universe u

namespace KLOS.HP647.Leaf

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [QuasiCompact f]

theorem smooth_general_on [CharZero k] [LocallyOfFiniteType f] {L : X.Modules}
    [IsInvertibleModule X L] (V : LinSys f L) [FiniteDimensional k V] (O : X.Opens)
    (hbf : ∀ x ∈ O, ∃ s ∈ V, x ∉ zeroLocus L s) (hsm : ∀ x ∈ O, x ∈ f.smoothLocus) :
    IsGeneral (k := k) (V := V) (fun s =>
      ∀ p : (zeroSchemeOfSection X L (sec s)).subscheme,
        (zeroSchemeOfSection X L (sec s)).subschemeι p ∈ O →
          SmoothAt ((zeroSchemeOfSection X L (sec s)).subschemeι ≫ f) p) := by
  classical
  haveI : Infinite k := CharZero.infinite k
  haveI hinvM := S16.isInvertible_of_module L
  haveI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L 1 := S16.flf_one _
  set j : O.toScheme ⟶ X := O.ι with hjdef
  set f' : O.toScheme ⟶ Spec (.of k) := j ≫ f with hf'def
  haveI : LocallyOfFiniteType f' := inferInstance
  haveI : QuasiCompact f' := by
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    haveI : QuasiCompact j := inferInstance
    exact inferInstance
  set M' : O.toScheme.Modules := (Scheme.Modules.pullback j).obj L with hM'
  haveI hinvM' : IsInvertibleModule O.toScheme M' :=
    Stacks.Chow.GenuineChern.isInvertible_pullback j _
  let φ₀ : Stacks.Bertini.globalSections k f L →ₗ[k] Stacks.Bertini.globalSections k f' M' :=
    S16.restrLin f j L
  let V' : LinSys f' M' := Submodule.map φ₀ V
  haveI : FiniteDimensional k V' := inferInstance
  have hbpf : IsBaseFree V' := by
    intro x
    obtain ⟨s, hs, hx⟩ := hbf (j.base x) x.2
    refine ⟨φ₀ s, Submodule.mem_map.2 ⟨s, hs, rfl⟩, ?_⟩
    show x ∉ (zeroSchemeOfSection O.toScheme ((Scheme.Modules.pullback j).obj L)
      (pullbackGlobalSections j L (show Γ(L, ⊤) from s))).support
    rw [SectionZeroScheme.zeroSchemeOfSection_pullback j _ 1 _]
    intro hx'
    rw [Scheme.IdealSheafData.support_comap] at hx'
    exact hx hx'
  have hZ' : Smooth ((⊥ : O.toScheme.IdealSheafData).subschemeι ≫ f') := by
    have : Smooth f' := by
      have h : f'.smoothLocus = j ⁻¹ᵁ f.smoothLocus :=
        (Scheme.Hom.preimage_smoothLocus_eq j f).symm
      rw [← Scheme.Hom.smoothLocus_eq_top_iff, h, eq_top_iff]
      rintro x -
      exact hsm (j.base x) x.2
    infer_instance
  have key := bertini_smooth f' V' hbpf ⊥ hZ'
  let φ : V →ₗ[k] V' := φ₀.submoduleMap V
  have hφ : Function.Surjective φ := LinearMap.submoduleMap_surjective φ₀ V
  refine (S16.isGeneral_comap_surjective φ hφ key).mono fun s hs => ?_
  set D := zeroSchemeOfSection X L (sec s) with hD
  obtain ⟨eQ, hQ⟩ := S16.exists_iso_comap_open D O
  have hsup : D.comap j = (⊥ : O.toScheme.IdealSheafData) ⊔
      zeroSchemeOfSection O.toScheme M' (sec (φ s)) := by
    rw [bot_sup_eq, hD]
    exact (SectionZeroScheme.zeroSchemeOfSection_pullback j _ 1 (sec s)).symm
  obtain ⟨eC, hC⟩ := S16.exists_iso_of_eq hsup
  have hsm' : Smooth ((D.subschemeι ⁻¹ᵁ O).ι ≫ D.subschemeι ≫ f) := by
    have h1 : Smooth (eC.hom ≫ ((⊥ : O.toScheme.IdealSheafData) ⊔
        zeroSchemeOfSection O.toScheme M' (sec (φ s))).subschemeι ≫ f') := by
      haveI := hs
      infer_instance
    rw [← Category.assoc, hC] at h1
    have h2 : (D.comap j).subschemeι ≫ f' = eQ.hom ≫ (D.subschemeι ⁻¹ᵁ O).ι ≫ D.subschemeι ≫ f := by
      rw [hf'def, ← Category.assoc, ← hQ]
      simp only [Category.assoc]
    rw [h2] at h1
    haveI := h1
    have h3 : Smooth (eQ.inv ≫ eQ.hom ≫ (D.subschemeι ⁻¹ᵁ O).ι ≫ D.subschemeι ≫ f) := by
      infer_instance
    simpa using h3
  intro p hp
  exact ⟨D.subschemeι ⁻¹ᵁ O, hp, hsm'⟩

end KLOS.HP647.Leaf

end
