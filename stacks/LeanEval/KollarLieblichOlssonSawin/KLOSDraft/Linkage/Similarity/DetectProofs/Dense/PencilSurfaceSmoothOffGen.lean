module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.SmoothOff

set_option maxSynthPendingDepth 3

/-!
# Bertini smoothness off a closed set, for an arbitrary (not necessarily complete) linear system

A variant of `KLOS.Bertini.S16.smooth_general_at` in which the linear system `V ⊆ Γ(X, L)` is
arbitrary and only assumed to be base point free off the support of `W`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Chow Stacks.Ample
  KLOS.Bertini KLOS.Bertini.S16

universe u

namespace KLOS.Bertini.S16

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]

theorem smooth_general_off [CharZero k] [IsProper f] (W Z : X.IdealSheafData)
    (V : LinSys f L) [FiniteDimensional k V]
    (hbf : ∀ x : X, x ∉ (W.support : Set X) → ∃ s ∈ V, x ∉ zeroLocus L s) :
    IsGeneral (k := k) (V := V) (fun s =>
      ∀ p : (Z ⊔ zeroSchemeOfSection X L (sec s)).subscheme,
        (Z ⊔ zeroSchemeOfSection X L (sec s)).subschemeι p ∉ W.support →
        ∀ q : Z.subscheme,
          Z.subschemeι q = (Z ⊔ zeroSchemeOfSection X L (sec s)).subschemeι p →
          SmoothAt (Z.subschemeι ≫ f) q →
          SmoothAt ((Z ⊔ zeroSchemeOfSection X L (sec s)).subschemeι ≫ f) p) := by
  classical
  haveI : Infinite k := CharZero.infinite k
  haveI : LocallyOfFiniteType f := inferInstance
  haveI hinvM := isInvertible_of_module L
  haveI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L 1 := flf_one _
  obtain ⟨O, hO⟩ := exists_open_smoothLocus f Z
  set U' : X.Opens := O ⊓ openOff W with hU'def
  set j : U'.toScheme ⟶ X := U'.ι with hjdef
  set f' : U'.toScheme ⟶ Spec (.of k) := j ≫ f with hf'def
  haveI : LocallyOfFiniteType f' := inferInstance
  haveI : QuasiCompact f' := by
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    haveI : QuasiCompact j := inferInstance
    exact inferInstance
  set M' : U'.toScheme.Modules := (Scheme.Modules.pullback j).obj L with hM'
  haveI hinvM' : IsInvertibleModule U'.toScheme M' :=
    Stacks.Chow.GenuineChern.isInvertible_pullback j _
  let φ₀ : Stacks.Bertini.globalSections k f L →ₗ[k]
      Stacks.Bertini.globalSections k f' M' := restrLin f j L
  let V' : LinSys f' M' := Submodule.map φ₀ V
  haveI : FiniteDimensional k V' := inferInstance
  have hbpf : IsBaseFree V' := by
    intro x
    have hy : j.base x ∈ (W.support : Set X)ᶜ := x.2.2
    obtain ⟨s, hsV, hs⟩ := hbf (j.base x) hy
    refine ⟨φ₀ s, Submodule.mem_map.2 ⟨s, hsV, rfl⟩, ?_⟩
    show x ∉ (zeroSchemeOfSection U'.toScheme M' (pullbackGlobalSections j L (show Γ(L, ⊤) from s))).support
    rw [SectionZeroScheme.zeroSchemeOfSection_pullback j L 1 (show Γ(L, ⊤) from s)]
    intro hx
    rw [Scheme.IdealSheafData.support_comap] at hx
    exact hs hx
  set Z' : U'.toScheme.IdealSheafData := Z.comap j with hZ'def
  have hZ' : Smooth (Z'.subschemeι ≫ f') := by
    obtain ⟨eZ, hZe⟩ := exists_iso_comap_open Z U'
    have h1 : Smooth ((Z.subschemeι ⁻¹ᵁ U').ι ≫ Z.subschemeι ≫ f) := by
      haveI : LocallyOfFiniteType ((Z.subschemeι ⁻¹ᵁ U').ι ≫ Z.subschemeι ≫ f) := inferInstance
      rw [← Scheme.Hom.smoothLocus_eq_top_iff,
        ← Scheme.Hom.preimage_smoothLocus_eq (Z.subschemeι ⁻¹ᵁ U').ι (Z.subschemeι ≫ f)]
      rw [eq_top_iff]
      rintro x -
      show (Z.subschemeι ⁻¹ᵁ U').ι x ∈ (Z.subschemeι ≫ f).smoothLocus
      rw [← hO]
      exact (inf_le_left : U' ≤ O) x.2
    have h2 : Z'.subschemeι ≫ f' = eZ.hom ≫ (Z.subschemeι ⁻¹ᵁ U').ι ≫ Z.subschemeι ≫ f := by
      rw [hf'def, ← Category.assoc, ← hZe]
      simp only [Category.assoc]
    rw [h2]
    haveI := h1
    infer_instance
  have key := bertini_smooth f' V' hbpf Z' hZ'
  let φ : V →ₗ[k] V' := φ₀.submoduleMap V
  have hφ : Function.Surjective φ := LinearMap.submoduleMap_surjective φ₀ V
  refine (isGeneral_comap_surjective φ hφ key).mono fun s hs => ?_
  have hsec : sec (φ s) = pullbackGlobalSections j L (sec s) := rfl
  rw [hsec] at hs
  set D := Z ⊔ zeroSchemeOfSection X L (sec s) with hD
  obtain ⟨eQ, hQ⟩ := exists_iso_comap_open D U'
  have hsup : D.comap j = Z' ⊔ zeroSchemeOfSection U'.toScheme M'
      (pullbackGlobalSections j L (sec s)) := by
    rw [hD, Scheme.IdealSheafData.comap_sup, SectionZeroScheme.zeroSchemeOfSection_pullback j _ 1 (sec s)]
  obtain ⟨eC, hC⟩ := exists_iso_of_eq hsup
  have hsm : Smooth ((D.subschemeι ⁻¹ᵁ U').ι ≫ D.subschemeι ≫ f) := by
    have h1 : Smooth (eC.hom ≫ (Z' ⊔ zeroSchemeOfSection U'.toScheme M'
        (pullbackGlobalSections j L (sec s))).subschemeι ≫ f') := by
      haveI := hs
      infer_instance
    rw [← Category.assoc, hC] at h1
    have h2 : (D.comap j).subschemeι ≫ f' = eQ.hom ≫ (D.subschemeι ⁻¹ᵁ U').ι ≫ D.subschemeι ≫ f := by
      rw [hf'def, ← Category.assoc, ← hQ]
      simp only [Category.assoc]
    rw [h2] at h1
    haveI := h1
    have h3 : Smooth (eQ.inv ≫ eQ.hom ≫ (D.subschemeι ⁻¹ᵁ U').ι ≫ D.subschemeι ≫ f) := by
      infer_instance
    simpa using h3
  intro p hp q hq hqs
  have hpU' : D.subschemeι p ∈ U' := by
    refine ⟨?_, hp⟩
    have hq' : q ∈ (Z.subschemeι ≫ f).smoothLocus := (smoothAt_iff_mem_smoothLocus _ q).1 hqs
    rw [← hO] at hq'
    rw [← hq]
    exact hq'
  exact ⟨D.subschemeι ⁻¹ᵁ U', hpU', hsm⟩

end KLOS.Bertini.S16

end
