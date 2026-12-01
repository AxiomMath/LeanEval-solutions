module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PnIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelC2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelGraphRel
public import StacksFrontier.AlgebraicGeometry.Chow.ChernCap42.DivisorOfSectionCycle
public import StacksFrontier.AlgebraicGeometry.EnriquesSeveriZariski.SectionSelection

set_option maxSynthPendingDepth 3

/-!
# Fibres of the graph closure lie in the zero scheme (helpers for `Ji/Kernel.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji

open TopologicalSpace in
/-- **Vanishing of a section along an integral closed subscheme from a local factorisation.**
If on an open `W` containing the image `x` of the generic point of `Z` the restriction of the global
section `t` is `ρ • τ` with the function `ρ` restricting to `0` on an open `V ∋ η` of `Z`, then
`i^* t = 0`.  (The germ of `ρ` at `x` then lies in `ker (stalkMap i η) = 𝔪_x`, so the germ of `t`
lies in `𝔪_x • A_x`.) -/
theorem pullbackGlobalSection_eq_zero_of_local_smul {X Z : Scheme.{u}} [IsIntegral Z]
    [IsLocallyNoetherian Z] (i : Z ⟶ X) [IsClosedImmersion i] (A : X.Modules)
    [Stacks.Ample.IsInvertibleModule Z ((Scheme.Modules.pullback i).obj A)]
    (W : X.Opens) (hW : i (genericPoint Z) ∈ W) (V : Z.Opens) (hηV : genericPoint Z ∈ V)
    (hV : V ≤ i ⁻¹ᵁ W) (ρ : Γ(X, W)) (τ : Γ(A, W)) (t : Γ(A, ⊤))
    (hρ : i.appLE W V hV ρ = 0)
    (ht : A.presheaf.map (homOfLE le_top : W ⟶ ⊤).op t = ρ • τ) :
    Stacks.NonvanishingPullback.pullbackGlobalSection i A t = 0 := by
  refine Stacks.EnriquesSeveriZariski.pullbackGlobalSection_eq_zero_of_mem_maximalSmul i A rfl t ?_
  have h1 : (A.presheaf.Γgerm (i (genericPoint Z))).hom t =
      (A.presheaf.germ W (i (genericPoint Z)) hW).hom (A.presheaf.map (homOfLE le_top : W ⟶ ⊤).op t) := by
    exact (TopCat.Presheaf.germ_res_apply A.presheaf (homOfLE le_top : W ⟶ ⊤) _ hW t).symm
  rw [h1, ht, Stacks.ModuleStalk.germ_smul]
  refine Stacks.ModuleStalk.smul_mem_maximalSmul_of_mem_maximalIdeal ?_ _
  rw [← AlgebraicGeometry.ker_stalkMap_genericPoint_eq_maximalIdeal i, RingHom.mem_ker]
  have := Scheme.Hom.germ_stalkMap_apply i W (genericPoint Z) hW ρ
  rw [this]
  have h2 : Z.presheaf.germ V (genericPoint Z) hηV (i.appLE W V hV ρ) =
      Z.presheaf.germ (i ⁻¹ᵁ W) (genericPoint Z) hW (i.app W ρ) := by
    exact TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE hV) (genericPoint Z) hηV (i.app W ρ)
  rw [← h2, hρ, map_zero]

open Stacks.ProjectiveFromSections TopologicalSpace in
/-- **Sum form of `pullbackGlobalSection_eq_zero_of_local_smul`**: if over `W` all the `t i` are
multiples `r i • t j₀` of one of them, then `i^* (∑ aᵢ tᵢ) = 0` as soon as `∑ aᵢ rᵢ` restricts to
`0` near the generic point of `Z`. -/
theorem pullbackGlobalSection_sum_eq_zero {X Z : Scheme.{u}} [IsIntegral Z]
    [IsLocallyNoetherian Z] (i : Z ⟶ X) [IsClosedImmersion i] (A : X.Modules)
    [Stacks.Ample.IsInvertibleModule Z ((Scheme.Modules.pullback i).obj A)]
    {n : ℕ} (t : Fin n → Γ(A, ⊤)) (a : Fin n → Γ(X, ⊤)) (W : X.Opens)
    (hW : i (genericPoint Z) ∈ W) (V : Z.Opens) (hηV : genericPoint Z ∈ V) (hV : V ≤ i ⁻¹ᵁ W)
    (r : Fin n → Γ(X, W)) (j₀ : Fin n)
    (hr : ∀ i', resT W (t i') = r i' • resT W (t j₀))
    (hρ : i.appLE W V hV (∑ i', X.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (a i') * r i') = 0) :
    Stacks.NonvanishingPullback.pullbackGlobalSection i A (∑ i', a i' • t i') = 0 := by
  refine pullbackGlobalSection_eq_zero_of_local_smul i A W hW V hηV hV _ (resT W (t j₀)) _ hρ ?_
  have : A.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (∑ i', a i' • t i') =
      ∑ i', (X.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (a i') * r i') • resT W (t j₀) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [mul_smul, ← hr i']
    exact resM_smul (L := A) (le_top : W ≤ ⊤) (a i') (t i')
  rw [this, Finset.sum_smul]

section Chart

attribute [local instance] MvPolynomial.gradedAlgebra

open KLOS.Neron MvPolynomial HomogeneousLocalization

variable {k : Type u} [Field k] {m : ℕ}

theorem gElt_self (j : Fin (m + 1)) : gElt (k := k) j j = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [gElt, chartElt, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_one]
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
  simp

/-- **A rational point of `ℙᵐ` with `c j₀ ≠ 0` lies in the chart `D₊(X_{j₀})`, with affine
coordinates `c i / c j₀`.** -/
theorem coords_chart (u' : RatPt (Pn.toSpec k m)) (c : Fin (m + 1) → k) (hc : IsCoordsOf c u')
    (j₀ : Fin (m + 1)) (hj₀ : c j₀ ≠ 0) :
    ∃ φ : Away (homogeneousSubmodule (Fin (m + 1)) k) (X j₀ : MvPolynomial (Fin (m + 1)) k) →+* k,
      Spec.map (CommRingCat.ofHom φ) ≫
        Proj.awayι (homogeneousSubmodule (Fin (m + 1)) k) (X j₀ : MvPolynomial (Fin (m + 1)) k)
          (X_mem j₀) one_pos = u'.1 ∧
      ∀ i, φ (gElt j₀ i) = c i / c j₀ := by
  classical
  let y : Spec (CommRingCat.of k) := default
  have hrange : ∀ S : Set (Pn k m), Set.range u'.1.base ⊆ S ↔ u'.1.base y ∈ S := by
    intro S
    refine ⟨fun h => h ⟨y, rfl⟩, ?_⟩
    rintro h _ ⟨z, rfl⟩
    rw [Subsingleton.elim z y]
    exact h
  have hf := X_mem (k := k) j₀
  have hmem : Set.range u'.1.base ⊆
      (Proj.basicOpen (homogeneousSubmodule (Fin (m + 1)) k) (X j₀ : MvPolynomial (Fin (m + 1)) k) :
        Set (Pn k m)) := (hc 1 ⟨X j₀, X_mem j₀⟩).2 (by simpa using hj₀)
  have hsub : Set.range u'.1.base ⊆ Set.range (Proj.awayι (homogeneousSubmodule (Fin (m + 1)) k)
      (X j₀ : MvPolynomial (Fin (m + 1)) k) hf one_pos).base := by
    have := congrArg (fun U : (Pn k m).Opens => (U : Set (Pn k m)))
      (Proj.opensRange_awayι (homogeneousSubmodule (Fin (m + 1)) k)
        (X j₀ : MvPolynomial (Fin (m + 1)) k) hf one_pos)
    simp only [Scheme.Hom.coe_opensRange] at this
    rw [this]; exact hmem
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift (Proj.awayι
    (homogeneousSubmodule (Fin (m + 1)) k) (X j₀ : MvPolynomial (Fin (m + 1)) k) hf one_pos) u'.1 hsub)
  have hfac : Spec.map φ ≫ Proj.awayι (homogeneousSubmodule (Fin (m + 1)) k)
      (X j₀ : MvPolynomial (Fin (m + 1)) k) hf one_pos = u'.1 := by
    rw [hφ]; exact IsOpenImmersion.lift_fac _ _ _
  have hsec : ∀ a : k, φ.hom (rK j₀ a) = a := by
    have h := u'.2
    rw [← hfac] at h
    unfold Pn.toSpec KLOS.LeanEvalDefs.projToSpec at h
    rw [Category.assoc, Proj.awayι_toSpecZero_assoc (homogeneousSubmodule (Fin (m + 1)) k)
      (X j₀ : MvPolynomial (Fin (m + 1)) k) hf one_pos,
      ← Spec.map_comp, ← Spec.map_comp] at h
    have h2 := Spec.map_injective (h.trans (Spec.map_id _).symm)
    intro a
    exact congrArg (fun f => f.hom a) h2
  refine ⟨φ.hom, hfac, fun i => ?_⟩
  set a : k := φ.hom (gElt j₀ i) with ha
  let P : MvPolynomial (Fin (m + 1)) k := X i - C a * X j₀
  have hP : P ∈ homogeneousSubmodule (Fin (m + 1)) k 1 := by
    rw [mem_homogeneousSubmodule]
    exact (isHomogeneous_X k i).sub (by simpa using (isHomogeneous_C_mul_X a j₀))
  have hchart : chartElt (homogeneousSubmodule (Fin (m + 1)) k) hf P hP = gElt j₀ i - rK j₀ a := by
    rw [← Theta_eq j₀ P hP]
    simp [P, Theta, gElt_self]
  have hzero : φ.hom (chartElt (homogeneousSubmodule (Fin (m + 1)) k) hf P hP) = 0 := by
    rw [hchart, map_sub, hsec]; simp [ha]
  have hnot : ¬ Set.range u'.1.base ⊆ (Proj.basicOpen (homogeneousSubmodule (Fin (m + 1)) k) P :
      Set (Pn k m)) := by
    rw [hrange]
    have h1 : u'.1.base y = (Proj.awayι (homogeneousSubmodule (Fin (m + 1)) k)
        (X j₀ : MvPolynomial (Fin (m + 1)) k) hf one_pos).base ((Spec.map φ).base y) := by
      rw [← hfac]; rfl
    rw [h1]
    rw [awayι_mem_basicOpen_iff]
    have hy : y.asIdeal = ⊥ := @Ideal.eq_bot_of_prime _ _ y.asIdeal y.isPrime
    change ¬ _ ∉ Ideal.comap φ.hom y.asIdeal
    rw [Ideal.mem_comap, hy, Ideal.mem_bot]
    simpa using hzero
  have h0 : eval c P = 0 := by
    by_contra hne
    exact hnot ((hc 1 ⟨P, hP⟩).2 hne)
  simp only [P, map_sub, map_mul, eval_X, eval_C] at h0
  rw [eq_div_iff hj₀]
  linear_combination (-1 : k) * h0



/-- The open immersion `Spec (A_f)₀ ⟶ Proj A` followed by sections: the section `awayToSection a`
of `D₊(f)` pulls back to the element `a` of `Γ(Spec (A_f)₀, ⊤)`. -/
theorem awayι_appLE_awayToSection {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (f : A) (hf : f ∈ 𝒜 1)
    (h : (⊤ : (Spec (CommRingCat.of (Away 𝒜 f))).Opens) ≤
      Proj.awayι 𝒜 f hf one_pos ⁻¹ᵁ Proj.basicOpen 𝒜 f)
    (a : Away 𝒜 f) :
    (Proj.awayι 𝒜 f hf one_pos).appLE (Proj.basicOpen 𝒜 f) ⊤ h (Proj.awayToSection 𝒜 f a) =
      (Scheme.ΓSpecIso (CommRingCat.of (Away 𝒜 f))).inv a := by
  set e := Proj.basicOpenIsoSpec 𝒜 f hf one_pos with he
  have h2 := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE e.inv (Proj.basicOpen 𝒜 f).ι (Proj.basicOpen 𝒜 f) ⊤ ⊤
      (fun y _ => y.2) (fun y _ => trivial)) (Proj.awayToSection 𝒜 f a)
  rw [ConcreteCategory.comp_apply] at h2
  have h3 : (Proj.awayι 𝒜 f hf one_pos).appLE (Proj.basicOpen 𝒜 f) ⊤ h (Proj.awayToSection 𝒜 f a) =
      (e.inv ≫ (Proj.basicOpen 𝒜 f).ι).appLE (Proj.basicOpen 𝒜 f) ⊤ _ (Proj.awayToSection 𝒜 f a) := rfl
  rw [h3, ← h2]
  have i1 : ∀ x, (Proj.basicOpen 𝒜 f).ι.appLE (Proj.basicOpen 𝒜 f) ⊤ (fun y _ => y.2) x =
      (Proj.basicOpen 𝒜 f).topIso.inv x := fun x => by
    first
      | rfl
      | (simp [Scheme.Opens.topIso_inv]; done)
      | (simp [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl)
  rw [i1]
  have i2 : e.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of (Away 𝒜 f))).inv a) =
      (Proj.basicOpen 𝒜 f).topIso.inv (Proj.awayToSection 𝒜 f a) := by
    have := ConcreteCategory.congr_hom (Proj.basicOpenToSpec_app_top 𝒜 f)
      ((Scheme.ΓSpecIso (CommRingCat.of (Away 𝒜 f))).inv a)
    have r1 : (Scheme.ΓSpecIso (CommRingCat.of (Away 𝒜 f))).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (Away 𝒜 f))).inv a) = a := Iso.inv_hom_id_apply _ _
    refine this.trans ?_
    change (Proj.basicOpen 𝒜 f).topIso.inv (Proj.awayToSection 𝒜 f
      ((Scheme.ΓSpecIso (CommRingCat.of (Away 𝒜 f))).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (Away 𝒜 f))).inv a))) = _
    rw [r1]
  rw [← i2]
  have i3 : e.inv.appLE ⊤ ⊤ (fun y _ => trivial) = e.inv.appTop := Scheme.Hom.appLE_eq_app e.inv (U := ⊤)
  rw [i3]
  have i4 := ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop e.inv e.hom)
    ((Scheme.ΓSpecIso (CommRingCat.of (Away 𝒜 f))).inv a)
  rw [Iso.inv_hom_id] at i4
  exact i4.symm

section ChartMap

attribute [local instance] MvPolynomial.gradedAlgebra

open KLOS.Neron MvPolynomial HomogeneousLocalization
open Stacks.AlgebraicGeometry.ProjPolyChart Stacks.TwistPullbackPinned

variable {k : Type u} [Field k] {m : ℕ}

theorem integralGradedHom_X (j : Fin (m + 1)) :
    integralGradedHom k m (X j : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ)) =
      (X j : MvPolynomial (Fin (m + 1)) k) := by
  simp [integralGradedHom_apply]

/-- **The chart of `Proj k[X]` over the chart of `Proj ℤ[T]`** along `Proj.map ψ`. -/
theorem chart_map (j : Fin (m + 1)) :
    ∃ θ : Away (polyGrading (ULift.{u} ℤ) m) (X j : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ)) →+*
        Away (homogeneousSubmodule (Fin (m + 1)) k) (X j : MvPolynomial (Fin (m + 1)) k),
      Proj.awayι (homogeneousSubmodule (Fin (m + 1)) k) (X j : MvPolynomial (Fin (m + 1)) k)
          (X_mem j) one_pos ≫
        Proj.map (integralGradedHom k m) (Stacks.AlgebraicGeometry.ProjBaseChange.irrelevant_le_map_integralGradedHom k m) =
      Spec.map (CommRingCat.ofHom θ) ≫ Proj.awayι (polyGrading (ULift.{u} ℤ) m)
        (X j : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ)) (X_mem_one _ _ j) one_pos ∧
      ∀ i, θ (coordFrac j i) = gElt j i := by
  have hψ := Stacks.AlgebraicGeometry.ProjBaseChange.irrelevant_le_map_integralGradedHom k m
  have key : ∀ (t : MvPolynomial (Fin (m + 1)) k)
      (ht : t ∈ homogeneousSubmodule (Fin (m + 1)) k 1)
      (e : integralGradedHom k m (X j : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ)) = t),
      ∃ θ : Away (polyGrading (ULift.{u} ℤ) m)
          (X j : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ)) →+*
          Away (homogeneousSubmodule (Fin (m + 1)) k) t,
        Proj.awayι (homogeneousSubmodule (Fin (m + 1)) k) t ht one_pos ≫
          Proj.map (integralGradedHom k m) hψ =
        Spec.map (CommRingCat.ofHom θ) ≫ Proj.awayι (polyGrading (ULift.{u} ℤ) m)
          (X j : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ)) (X_mem_one _ _ j) one_pos ∧
        ∀ i (a : MvPolynomial (Fin (m + 1)) k) (ha : a ∈ homogeneousSubmodule (Fin (m + 1)) k 1),
          integralGradedHom k m (X i : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ)) = a →
            θ (coordFrac j i) = chartElt (homogeneousSubmodule (Fin (m + 1)) k) ht a ha := by
    intro t ht e
    subst e
    refine ⟨Away.map (integralGradedHom k m) _ , Proj.awayι_comp_map (integralGradedHom k m) hψ
      one_pos _ (X_mem_one _ _ j), ?_⟩
    intro i a ha hai
    subst hai
    apply HomogeneousLocalization.val_injective
    unfold coordFrac
    erw [Away.map_mk]
    simp [chartElt, Away.mk]
  obtain ⟨θ, h1, h2⟩ := key (X j) (X_mem j) (integralGradedHom_X j)
  exact ⟨θ, h1, fun i => h2 i (X i) (X_mem i) (integralGradedHom_X i)⟩

end ChartMap

end Chart

section Graph

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

open KLOS.Neron Stacks.ProjectiveFromSections Stacks.TwistPullbackPinned Stacks.SectionsToProjectiveSpace
  TopologicalSpace

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {L : X.Modules}
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L] {m : ℕ} {σ : Fin (m + 1) → Γ(L, ⊤)}
  {X' : Scheme.{u}} {p : X' ⟶ X} {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}

/-- `pnIso` lies over `Spec k`. -/
theorem pnIso_hom_fst (k : Type u) [Field k] (m : ℕ) :
    (pnIso k m).hom ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = Pn.toSpec k m := by
  rw [Pn.toSpec_eq]
  exact Stacks.AlgebraicGeometry.ProjPolyChart.projCompare_fst k m

/-- A rational point of `ℙᵐ` has some nonzero homogeneous coordinate. -/
theorem exists_ne_zero_of_isCoordsOf (u : RatPt (Pn.toSpec k m)) (c : Fin (m + 1) → k)
    (hc : IsCoordsOf c u) : ∃ i, c i ≠ 0 := by
  classical
  let y : Spec (CommRingCat.of k) := default
  have hrange : ∀ S : Set (Pn k m), Set.range u.1.base ⊆ S ↔ u.1.base y ∈ S := by
    intro S
    refine ⟨fun h => h ⟨y, rfl⟩, ?_⟩
    rintro h _ ⟨z, rfl⟩
    rw [Subsingleton.elim z y]
    exact h
  obtain ⟨i, hi⟩ : ∃ i, u.1.base y ∈
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)
        (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) k) : Set (Pn k m)) := by
    have := Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)
      (MvPolynomial.X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) k) irrelevant_le_span_X
    have hx' : u.1.base y ∈ (⊤ : (Pn k m).Opens) := trivial
    rw [← this] at hx'
    simpa [TopologicalSpace.Opens.mem_iSup] using hx'
  refine ⟨i, ?_⟩
  have := (hc 1 ⟨MvPolynomial.X i, X_mem i⟩).1 ((hrange _).2 hi)
  simpa using this

/-- **Coordinates of the rational point in the chart** (the `pnIso`/`IsCoordsOf` bridge).  If `c₀`
are homogeneous coordinates of the rational point `u` of `ℙᵐ` (in the `Proj k[X₀,…,X_m]` model) and
`c₀ jj ≠ 0`, then `u` followed by `pnIso` and the projection to `ℙᵐ_ℤ` lands in the chart
`D₊(T_jj)` and the coordinate ratio `T_i / T_jj` pulls back to the constant `c₀ i / c₀ jj`. -/
theorem coord_ratio {U : Scheme.{u}} (j : U ⟶ Pn k m) (u : RatPt (j ≫ Pn.toSpec k m))
    (c₀ : Fin (m + 1) → k) (hc : IsCoordsOf c₀ (ratPtOfOpen j u)) (jj : Fin (m + 1))
    (hjj : c₀ jj ≠ 0) :
    ∃ h : (⊤ : (Spec (.of k)).Opens) ≤
        ((u.1 ≫ j ≫ (pnIso k m).hom) ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)))
          ⁻¹ᵁ chartOpen m jj,
      ∀ i, ((u.1 ≫ j ≫ (pnIso k m).hom) ≫
          projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))).appLE (chartOpen m jj) ⊤ h
          (ratioFn m jj i) = (Scheme.ΓSpecIso (.of k)).inv (c₀ i / c₀ jj) := by
  obtain ⟨φ, hφ, hφc⟩ := coords_chart (ratPtOfOpen j u) c₀ hc jj hjj
  obtain ⟨θ, hθ, hθc⟩ := chart_map (k := k) jj
  have hψ := Stacks.AlgebraicGeometry.ProjBaseChange.irrelevant_le_map_integralGradedHom k m
  have hw : (u.1 ≫ j ≫ (pnIso k m).hom) ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)) =
      Spec.map (CommRingCat.ofHom (φ.comp θ)) ≫ Proj.awayι (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading (ULift.{u} ℤ) m)
        (MvPolynomial.X jj : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ))
        (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one _ _ jj) one_pos := by
    calc (u.1 ≫ j ≫ (pnIso k m).hom) ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))
        = (ratPtOfOpen j u).1 ≫ (Stacks.AlgebraicGeometry.ProjPolyChart.projCompare k m ≫
            pullback.snd _ _) := by
          simp only [ratPtOfOpen, pnIso, asIso_hom, Category.assoc]
      _ = (ratPtOfOpen j u).1 ≫ Proj.map (Stacks.AlgebraicGeometry.ProjPolyChart.integralGradedHom k m) hψ := by
          rw [Stacks.AlgebraicGeometry.ProjPolyChart.projCompare_snd,
            Stacks.AlgebraicGeometry.ProjBaseChange.coordinateProjMap_eq_projMap]
      _ = Spec.map (CommRingCat.ofHom φ) ≫ (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)
            (MvPolynomial.X jj : MvPolynomial (Fin (m + 1)) k) (X_mem jj) one_pos ≫
            Proj.map (Stacks.AlgebraicGeometry.ProjPolyChart.integralGradedHom k m) hψ) := by
          rw [← hφ, Category.assoc]
      _ = _ := by
          rw [hθ, ← Category.assoc, ← Spec.map_comp]
          rfl
  set Θ : CommRingCat.of (HomogeneousLocalization.Away
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading (ULift.{u} ℤ) m)
      (MvPolynomial.X jj : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ))) ⟶ CommRingCat.of k :=
    CommRingCat.ofHom (φ.comp θ) with hΘ
  have hmem : ∀ y : Spec (.of k), ((u.1 ≫ j ≫ (pnIso k m).hom) ≫
      projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))) y ∈ chartOpen m jj := by
    intro y
    rw [hw, Scheme.Hom.comp_apply]
    have := Proj.opensRange_awayι (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading (ULift.{u} ℤ) m)
      (MvPolynomial.X jj : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ))
      (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one _ _ jj) one_pos
    have h5 : (Proj.awayι (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading (ULift.{u} ℤ) m)
      (MvPolynomial.X jj : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ))
      (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one _ _ jj) one_pos) ((Spec.map Θ) y) ∈
        Scheme.Hom.opensRange (Proj.awayι (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading (ULift.{u} ℤ) m)
      (MvPolynomial.X jj : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ))
      (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one _ _ jj) one_pos) := ⟨_, rfl⟩
    rw [this] at h5
    exact h5
  refine ⟨fun y _ => hmem y, fun i => ?_⟩
  have hmem2 : (⊤ : (Spec (.of k)).Opens) ≤ (Spec.map Θ ≫ Proj.awayι
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading (ULift.{u} ℤ) m)
      (MvPolynomial.X jj : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ))
      (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one _ _ jj) one_pos) ⁻¹ᵁ chartOpen m jj := by
    intro y _
    have := hmem y
    rw [hw] at this
    exact this
  have hmem3 : (⊤ : (Spec (CommRingCat.of (HomogeneousLocalization.Away
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading (ULift.{u} ℤ) m)
      (MvPolynomial.X jj : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ))))).Opens) ≤ (Proj.awayι
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading (ULift.{u} ℤ) m)
      (MvPolynomial.X jj : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ))
      (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one _ _ jj) one_pos) ⁻¹ᵁ chartOpen m jj := by
    intro y _
    have h5 := (Proj.opensRange_awayι (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading (ULift.{u} ℤ) m)
      (MvPolynomial.X jj : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ))
      (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one _ _ jj) one_pos)
    have h6 : (Proj.awayι (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading (ULift.{u} ℤ) m)
      (MvPolynomial.X jj : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ))
      (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one _ _ jj) one_pos) y ∈ Scheme.Hom.opensRange
        (Proj.awayι (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading (ULift.{u} ℤ) m)
      (MvPolynomial.X jj : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ))
      (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one _ _ jj) one_pos) := ⟨_, rfl⟩
    rw [h5] at h6
    exact h6
  rw [appLE_congr_hom hw (chartOpen m jj) ⊤ (fun y _ => hmem y) hmem2]
  have e2 := ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE (Spec.map Θ)
    (Proj.awayι (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading (ULift.{u} ℤ) m)
      (MvPolynomial.X jj : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ))
      (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one _ _ jj) one_pos)
    (chartOpen m jj) ⊤ ⊤ hmem3 (fun y _ => trivial)) (ratioFn m jj i)
  rw [ConcreteCategory.comp_apply] at e2
  rw [← e2]
  have e3 := awayι_appLE_awayToSection (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading (ULift.{u} ℤ) m)
    (MvPolynomial.X jj : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ))
    (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one _ _ jj) hmem3 (coordFrac jj i)
  have e3' : (Proj.awayι (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading (ULift.{u} ℤ) m)
      (MvPolynomial.X jj : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ))
      (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one _ _ jj) one_pos).appLE (chartOpen m jj) ⊤ hmem3
      (ratioFn m jj i) = (Scheme.ΓSpecIso _).inv (coordFrac jj i) := e3
  rw [e3']
  have e4 := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality Θ) (coordFrac jj i)
  have e5 : (Spec.map Θ).appLE ⊤ ⊤ (fun y _ => trivial) = (Spec.map Θ).appTop :=
    Scheme.Hom.appLE_eq_app (Spec.map Θ) (U := ⊤)
  rw [e5]
  refine e4.symm.trans ?_
  have e6 : Θ (coordFrac jj i) = c₀ i / c₀ jj := by
    change φ (θ (coordFrac jj i)) = _
    rw [hθc, hφc]
  change (Scheme.ΓSpecIso (CommRingCat.of k)).inv (Θ (coordFrac jj i)) = _
  rw [e6]

/-- The image of a scalar `c : k` in `Γ(X, 𝒪_X)`, the action of `k` on global sections. -/
abbrev bsc (f : X ⟶ Spec (.of k)) (c : k) : Γ(X, ⊤) := Stacks.Bertini.baseRingHom k f c

/-- **The section `p^* (∑ lᵢ σᵢ)` pulls back to zero along a fibre of `q` over a rational point.** -/
theorem fibre_pullback_eq_zero [IsIntegral X'] [IsLocallyNoetherian X'] (hG : IsGraphClosure σ f X' p q)
    (hU : Nonempty (baseFreeOpen σ)) {U : Scheme.{u}} (j : U ⟶ Pn k m)
    (u : RatPt (j ≫ Pn.toSpec k m)) (c₀ : Fin (m + 1) → k)
    (hc : IsCoordsOf c₀ (ratPtOfOpen j u)) (l : Fin (m + 1) → k) (hl : ∑ i, l i * c₀ i = 0)
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] (ι : Y ⟶ X') [IsClosedImmersion ι]
    (ν : Y ⟶ Spec (.of k)) (hιq : ι ≫ q = ν ≫ u.1 ≫ j ≫ (pnIso k m).hom) :
    pullbackGlobalSections (ι ≫ p) L
      (∑ i, bsc f (l i) • σ i) = 0 := by
  obtain ⟨j₀, hj₀⟩ := exists_ne_zero_of_isCoordsOf (ratPtOfOpen j u) c₀ hc
  obtain ⟨h, hratio⟩ := coord_ratio j u c₀ hc j₀ hj₀
  haveI : Stacks.Ample.IsInvertibleModule X' ((Scheme.Modules.pullback p).obj L) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback p L
  haveI : Stacks.Ample.IsInvertibleModule Y
      ((Scheme.Modules.pullback ι).obj ((Scheme.Modules.pullback p).obj L)) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback ι _
  have hν : ι ≫ p ≫ f = ν := by
    calc ι ≫ p ≫ f = ι ≫ q ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) := by
          rw [hG.over_k]
      _ = ν ≫ u.1 ≫ j ≫ (pnIso k m).hom ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) := by
          rw [← Category.assoc ι q, hιq]; simp only [Category.assoc]
      _ = ν := by
          rw [pnIso_hom_fst, u.2]; simp
  have e : ι ≫ gInt q = ν ≫ ((u.1 ≫ j ≫ (pnIso k m).hom) ≫
      projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))) := by
    simp only [gInt, ← Category.assoc, hιq]
  have hιW : ∀ y : Y, ι y ∈ gInt q ⁻¹ᵁ chartOpen m j₀ := fun y => by
    have h1 := h (Set.mem_univ (ν y))
    have h2 : gInt q (ι y) = ((u.1 ≫ j ≫ (pnIso k m).hom) ≫
        projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))) (ν y) := by
      calc gInt q (ι y) = (ι ≫ gInt q) y := (Scheme.Hom.comp_apply _ _ _).symm
        _ = (ν ≫ ((u.1 ≫ j ≫ (pnIso k m).hom) ≫
            projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)))) y := by rw [e]
        _ = _ := Scheme.Hom.comp_apply _ _ _
    show gInt q (ι y) ∈ chartOpen m j₀
    rw [h2]; exact h1
  have hV : (⊤ : Y.Opens) ≤ ι ⁻¹ᵁ (gInt q ⁻¹ᵁ chartOpen m j₀) := fun y _ => hιW y
  have hηj : genericPoint X' ∈ gInt q ⁻¹ᵁ chartOpen m j₀ :=
    ((genericPoint_spec X').mem_open_set_iff (gInt q ⁻¹ᵁ chartOpen m j₀).isOpen).2
      ⟨ι (genericPoint Y), Set.mem_univ _, hιW _⟩
  have key := pullbackGlobalSection_sum_eq_zero ι ((Scheme.Modules.pullback p).obj L)
    (fun i => pullbackGlobalSections p L (σ i)) (fun i => p.appTop (bsc f (l i)))
    (gInt q ⁻¹ᵁ chartOpen m j₀) (hιW _) ⊤ trivial hV
    (fun i => (gInt q).appLE (chartOpen m j₀) (gInt q ⁻¹ᵁ chartOpen m j₀) le_rfl (ratioFn m j₀ i))
    j₀ (fun i => graph_relation hG hU i j₀ hηj) ?hρ
  · have hs : pullbackGlobalSections p L (∑ i, bsc f (l i) • σ i) =
        ∑ i, p.appTop (bsc f (l i)) • pullbackGlobalSections p L (σ i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul p L _ _
    have hcomp := AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp ι p L
      (∑ i, bsc f (l i) • σ i)
    rw [← hcomp, hs, Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection,
      key]
    exact map_zero _
  · let bY : k →+* Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ ν.appTop).hom
    have F1 : ∀ (c : k) (W : X'.Opens) (hV' : (⊤ : Y.Opens) ≤ ι ⁻¹ᵁ W),
        ι.appLE W ⊤ hV' (X'.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (p.appTop (bsc f c))) =
          bY c := by
      intro c W hV'
      have h1 : ι.appLE W ⊤ hV' (X'.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (p.appTop (bsc f c))) =
          ι.appTop (p.appTop (bsc f c)) := by
        have := Scheme.Hom.map_appLE ι (U := W) (V := ⊤) (U' := ⊤) hV' (homOfLE le_top : W ⟶ ⊤).op
        have h3 := ConcreteCategory.congr_hom this (p.appTop (bsc f c))
        rw [ConcreteCategory.comp_apply] at h3
        refine h3.trans ?_
        have h4 : ι.appLE ⊤ ⊤ (le_top : (⊤ : Y.Opens) ≤ ι ⁻¹ᵁ ⊤) = ι.appTop :=
          Scheme.Hom.appLE_eq_app ι (U := ⊤)
        rw [h4]
      rw [h1]
      have h2 : ι.appTop (p.appTop (bsc f c)) =
          ((Scheme.ΓSpecIso (.of k)).inv ≫ (ι ≫ p ≫ f).appTop).hom c := rfl
      rw [h2, hν]
    have F2 : ∀ i, ι.appLE (gInt q ⁻¹ᵁ chartOpen m j₀) ⊤ hV
        ((gInt q).appLE (chartOpen m j₀) (gInt q ⁻¹ᵁ chartOpen m j₀) le_rfl (ratioFn m j₀ i)) =
          bY (c₀ i / c₀ j₀) := by
      intro i
      set D := chartOpen m j₀ with hD
      set x := ratioFn m j₀ i with hx
      have h1 := ConcreteCategory.congr_hom
        (Scheme.Hom.appLE_comp_appLE ι (gInt q) D (gInt q ⁻¹ᵁ D) ⊤ le_rfl hV) x
      rw [ConcreteCategory.comp_apply] at h1
      refine h1.trans ?_
      have h2 := appLE_congr_hom e D ⊤ (hV : ⊤ ≤ (ι ≫ gInt q) ⁻¹ᵁ D)
        (fun y _ => h (Set.mem_univ (ν y)))
      rw [h2]
      have h3 := ConcreteCategory.congr_hom
        (Scheme.Hom.appLE_comp_appLE ν ((u.1 ≫ j ≫ (pnIso k m).hom) ≫
          projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))) D ⊤ ⊤ h le_rfl) x
      rw [ConcreteCategory.comp_apply] at h3
      rw [← h3, hratio i]
      have h4 : ν.appLE ⊤ ⊤ (le_top : (⊤ : Y.Opens) ≤ ν ⁻¹ᵁ ⊤) = ν.appTop :=
        Scheme.Hom.appLE_eq_app ν (U := ⊤)
      rw [h4]
      rfl
    simp only [map_sum, map_mul, F1, F2]
    have h0 : ∑ i, l i * (c₀ i / c₀ j₀) = 0 := by
      simp only [← mul_div_assoc, ← Finset.sum_div, hl, zero_div]
    calc ∑ i, bY (l i) * bY (c₀ i / c₀ j₀) = bY (∑ i, l i * (c₀ i / c₀ j₀)) := by
          simp only [map_sum, map_mul]
      _ = 0 := by rw [h0, map_zero]

/-- If the base locus is everything (on an integral `X`), all the sections `σ i` vanish. -/
theorem section_eq_zero_of_not_nonempty [IsIntegral X] (h : ¬ Nonempty (baseFreeOpen σ))
    (i : Fin (m + 1)) : σ i = 0 := by
  by_contra hne
  have hη : genericPoint X ∈ baseLocus σ := by
    by_contra hη
    exact h ⟨⟨genericPoint X, hη⟩⟩
  have hmem := hη i
  refine Stacks.ChernCap42.genericPoint_notMem_range_subschemeι_zeroScheme L (σ i) hne ?_
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact hmem

/-- **The fibre of `q` over a rational point of `U` lies in the zero scheme `Z(∑ lᵢ σᵢ)`** whenever
`∑ lᵢ c₀ᵢ = 0` for homogeneous coordinates `c₀` of the point. -/
theorem fibre_factors_zeroScheme [IsIntegral X] [IsIntegral X'] [IsLocallyNoetherian X'] (hG : IsGraphClosure σ f X' p q)
    {U T : Scheme.{u}} (j : U ⟶ Pn k m) (π : T ⟶ U) (ιT : T ⟶ X')
    (hcomm : ιT ≫ q = π ≫ j ≫ (pnIso k m).hom)
    (u : RatPt (j ≫ Pn.toSpec k m)) (c₀ : Fin (m + 1) → k)
    (hc : IsCoordsOf c₀ (ratPtOfOpen j u)) (l : Fin (m + 1) → k) (hl : ∑ i, l i * c₀ i = 0)
    [IsIntegral (fibre π u.1)] [IsLocallyNoetherian (fibre π u.1)]
    [IsClosedImmersion (fibreι π u.1 ≫ ιT)] :
    ∃ g : fibre π u.1 ⟶ (Stacks.Divisors.zeroScheme X L (∑ i, bsc f (l i) • σ i)).subscheme,
      g ≫ (Stacks.Divisors.zeroScheme X L (∑ i, bsc f (l i) • σ i)).subschemeι =
        fibreι π u.1 ≫ ιT ≫ p := by
  have key : pullbackGlobalSections ((fibreι π u.1 ≫ ιT) ≫ p) L (∑ i, bsc f (l i) • σ i) = 0 := by
    by_cases hU : Nonempty (baseFreeOpen σ)
    · refine fibre_pullback_eq_zero hG hU j u c₀ hc l hl (fibreι π u.1 ≫ ιT) (pullback.snd π u.1) ?_
      calc (fibreι π u.1 ≫ ιT) ≫ q = fibreι π u.1 ≫ π ≫ j ≫ (pnIso k m).hom := by
            rw [Category.assoc, hcomm]
        _ = _ := by
            rw [← Category.assoc (fibreι π u.1) π,
              show fibreι π u.1 ≫ π = pullback.snd π u.1 ≫ u.1 from pullback.condition]
            exact Category.assoc _ _ _
    · have h0 : ∀ i, σ i = 0 := section_eq_zero_of_not_nonempty hU
      simp only [h0, smul_zero, Finset.sum_const_zero]
      exact map_zero _
  obtain ⟨g, hg⟩ := (Stacks.Divisors.pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X L _ _).1 key
  exact ⟨g, by rw [hg, Category.assoc]⟩

end Graph

end KLOS.Ji

end
