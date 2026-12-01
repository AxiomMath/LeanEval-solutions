module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyGC2Model.Stalk

set_option maxSynthPendingDepth 3

/-!
# Model of the generic fibre: existence and basic properties of ratio data

Part of the split of `KernelFamilyGC2Model`; see that file for the overview.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Classical Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini

universe u

namespace KLOS.Ji.GC

section Model

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L₀ : X.Modules} [IsInvertibleModule X L₀] {d : ℕ}
  {V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))} {m : ℕ}
variable (hX : NPVar X k f) [IsProper f]
  (hm : 2 ≤ m) (hdim : topologicalKrullDim X = ((m + 1 : ℕ) : WithBot ℕ∞))
  (hL₀ : IsVeryAmpleModule f L₀) (hd : 2 ≤ d) (τ : Fin (m + 1) → V)
  (hfin : (baseLocus (L := tensorPowModule X L₀ (d : ℤ))
    (fun i => KLOS.Bertini.sec (τ i))).Finite)
  (hred : IsReduced (cut ⊥ (fun _ : Fin (m + 1) => tensorPowModule X L₀ (d : ℤ))
        (fun i => KLOS.Bertini.sec (τ i))).subscheme)
  (X' : Scheme.{u}) (p : X' ⟶ X) (q : X' ⟶ projectiveSpaceOver m (Spec (.of k)))
  (hG : IsGraphClosure (L := tensorPowModule X L₀ (d : ℤ)) (fun i => KLOS.Bertini.sec (τ i))
    f X' p q)
  (hq : IsDominant q)

include hX hm hdim hL₀ hd hfin hred hG hq


/-- **(Leaf 1, construction.)**  The generic fibre `F = X'_η` maps into
`Z = Z(τᵢ − tᵢ τ₀ : i = 1..m) ⊆ X_K` for suitable `tᵢ ∈ K = k(ℙᵐ)` (namely `tᵢ = τᵢ/τ₀`, the
pull-back under the graph map of the coordinate ratio `xᵢ/x₀`): the sections `sᵢ` vanish on the
image of `F`, because on the dense open `F ∖ E` the point of `X_K` has coordinates `(τ₀:⋯:τ_m)`
proportional to the generic point of `ℙᵐ`, i.e. `τᵢ = tᵢ τ₀` (compatibility `hG.compat` of the
graph closure), and `F` is reduced (integral generic fibre of the integral `X'` over the dominant
`q`), so the factorisation through `Z` exists scheme-theoretically (a morphism from a reduced scheme
factors through a closed subscheme iff it does so set-theoretically).  Size: medium. -/
theorem RatioData.nonempty :
    Nonempty (RatioData τ p q hG.over_k) := by
  obtain ⟨t, ht⟩ := exists_ratio_pullback_eq_zero hX hm hdim hL₀ hd τ hfin hred X' p q hG hq
  obtain ⟨π, hπ⟩ := factorsThrough_cut_of_pullback_eq_zero
    (fun _ : Fin m => Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ)))
    (ratioSec τ t) (genFibreToBC p q hG.over_k) ht
  exact ⟨⟨t, π, hπ⟩⟩

/-- **A point of the generic fibre `F = X'_η` lying over `U = X ∖ B`**: the generic point of `X'`
lies over `η` (as `q` is dominant) and over `U` (as `U ≠ ∅`). -/
theorem exists_fibre_point_mem :
    ∃ (ξ : X') (w : q.fiber (genericPoint _)), q.fiberι (genericPoint _) w = ξ ∧
      p ξ ∈ (baseFreeOpen (L := tensorPowModule X L₀ (d : ℤ))
        (fun i => KLOS.Bertini.sec (τ i)) : Set X) := by
  haveI : IsIntegral X := hX.isIntegral
  haveI : IsLocallyNoetherian X := hX.isLocallyNoetherian
  haveI := hG.isIntegral
  have h3 : 3 ≤ topologicalKrullDim X := by
    rw [hdim]; exact_mod_cast (by omega : 3 ≤ m + 1)
  obtain ⟨u, hu⟩ := KLOS.Ji.baseFreeOpen_nonempty_of_finite'
    (fun i => KLOS.Bertini.sec (τ i)) hX h3 hfin
  set ξ : X' := genericPoint X'
  have hξ : IsGenericPoint ξ (Set.univ : Set X') := genericPoint_spec X'
  have hqξ : q ξ = genericPoint _ := by
    have := hξ.image q.continuous
    have hc : closure (q '' Set.univ) = Set.univ := by
      have : DenseRange q := hq.denseRange
      simpa [DenseRange, Set.image_univ] using this.closure_eq
    rw [hc] at this
    exact this.eq (genericPoint_spec _)
  have hpξ : p ξ ∈ (baseFreeOpen (fun i => KLOS.Bertini.sec (τ i)) : Set X) := by
    haveI := hG.isIso_over
    have hsurj : Function.Surjective (p ∣_ baseFreeOpen (fun i => KLOS.Bertini.sec (τ i))) :=
      (inferInstance : Surjective _).surj
    obtain ⟨y, hy⟩ := hsurj ⟨u, hu⟩
    have hy' : p y.1 = u := by
      have := congrArg Subtype.val hy
      rwa [morphismRestrict_base_coe] at this
    have hopen : IsOpen (p ⁻¹' (baseFreeOpen (fun i => KLOS.Bertini.sec (τ i)) : Set X)) :=
      (baseFreeOpen (fun i => KLOS.Bertini.sec (τ i))).2.preimage p.continuous
    exact (hξ.mem_open_set_iff hopen).mpr ⟨y.1, trivial, by simpa [hy'] using hu⟩
  obtain ⟨w, hw⟩ : ξ ∈ Set.range (q.fiberι (genericPoint _)) := by
    rw [Scheme.Hom.range_fiberι]; exact hqξ
  exact ⟨ξ, w, hw, hpξ⟩

variable {τ X' p q} (D : RatioData τ p q hG.over_k)
include D

/-- `π : F ⟶ Z` is proper: `F` is proper over `K` (base change of the proper `q`) and `Z` is
separated over `K` (closed in the proper `X_K`). -/
theorem RatioData.proper : IsProper D.π := by
  haveI := hG.isProper_q
  haveI : IsProper (modelHom τ D.t) := by
    haveI : IsProper (Lefschetz.bcStruct f (genK k m)) := (KLOS.Ji.BC.npvar_baseChange_of_npvar (K := genK k m) hX).isProper
    unfold modelHom
    infer_instance
  have hc : D.π ≫ modelHom τ D.t = q.fiberToSpecResidueField (genericPoint _) := by
    unfold modelHom
    rw [← Category.assoc, D.comp]
    exact pullback.lift_snd _ _ _
  haveI : IsProper (D.π ≫ modelHom τ D.t) := by
    rw [hc]
    exact inferInstanceAs (IsProper (pullback.snd q _))
  exact IsProper.of_comp D.π (modelHom τ D.t)

/-- **(Leaf 3a, the points of `Z` over `U = X ∖ B` are the points of the graph over `η`.)**
Let `T` be a scheme with `a : T ⟶ U` and `b : T ⟶ Spec K` over `k` such that `(a, b) : T ⟶ X_K`
factors through `Z = Z(τᵢ − tᵢ τ₀)`.  Then `φ_U ∘ a = η ∘ b` (as maps `T ⟶ ℙᵐ_k`, `η` the generic
point of `ℙᵐ`).

Proof route: (1) the K-point `[1 : t] : Spec K ⟶ ℙᵐ_k` (`toProjectiveSpaceOver` of the trivial module
with sections `(1, t₁, …, t_m)`) satisfies `φ_U ∘ a = [1:t] ∘ b` iff `a^*τᵢ₊₁ = b^*tᵢ · a^*τ₀`
(`Stacks.ProjectiveSpaceModuli.eq_toProjectiveSpaceOver_iff`; use that the `τ` generate `L` on `U`,
so `τ₀` generates `a^*L` once the relations hold), which is the factorisation through `Z`
(`pullbackSection_eq_zero_iff_factorsThrough_zeroScheme`).  (2) `[1:t] = η`: apply this to the nonempty
`T = F ∩ p⁻¹(U)` (generic point of `X'`, `U ≠ ∅`) with `a = p`, which also satisfies `φ_U ∘ a = η ∘ b`
by `hG.compat`, and `b` is an epimorphism (`Spec` of a field extension).  Size: large. -/
theorem RatioData.homOfCoords_eq :
    Stacks.ProjectiveSpaceModuli.homOfCoords (tcoord D.t) (span_tcoord D.t) =
      (projectiveSpaceOver m (Spec (.of k))).fromSpecResidueField
        (genericPoint (projectiveSpaceOver m (Spec (.of k)))) ≫
        projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)) := by
  obtain ⟨ξ, w, hw, hpξ⟩ := exists_fibre_point_mem hX hm hdim hL₀ hd τ hfin hred X' p q hG hq
  set U := baseFreeOpen (L := tensorPowModule X L₀ (d : ℤ)) (fun i => KLOS.Bertini.sec (τ i))
    with hU
  set ι := q.fiberι (genericPoint (projectiveSpaceOver m (Spec (.of k)))) with hι
  let V : (q.fiber (genericPoint (projectiveSpaceOver m (Spec (.of k))))).Opens := (ι ≫ p) ⁻¹ᵁ U
  haveI : Nonempty V := ⟨⟨w, by
    show p (ι w) ∈ (U : Set X)
    rw [hw]; exact hpξ⟩⟩
  have hr : Set.range (V.ι ≫ ι ≫ p) ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact x.2
  let a0 : V.toScheme ⟶ (U : Scheme.{u}) := IsOpenImmersion.lift U.ι (V.ι ≫ ι ≫ p) hr
  have ha0 : a0 ≫ U.ι = V.ι ≫ ι ≫ p := IsOpenImmersion.lift_fac _ _ hr
  let b0 : V.toScheme ⟶ Spec (.of (genK k m)) := V.ι ≫ q.fiberToSpecResidueField (genericPoint _)
  have hab : (a0 ≫ U.ι) ≫ f = b0 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (genK k m))) := by
    rw [ha0, Category.assoc, Category.assoc, ← hG.over_k, ← Category.assoc ι q, Scheme.Hom.fiber_fac,
      Category.assoc, Category.assoc, specMap_algebraMap_genK]
  have hπ0 : (V.ι ≫ D.π) ≫ (modelIdeal τ D.t).subschemeι = pullback.lift (a0 ≫ U.ι) b0 hab := by
    rw [Category.assoc, D.comp]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ha0]
      unfold genFibreToBC
      rw [pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd]
      unfold genFibreToBC
      rw [pullback.lift_snd]
  have h1 := comp_graphMap_toIntegral_eq τ D.t a0 b0 hab (V.ι ≫ D.π) hπ0
  have h2 : a0 ≫ graphMap (L := tensorPowModule X L₀ (d : ℤ)) (fun i => KLOS.Bertini.sec (τ i)) f =
      b0 ≫ (projectiveSpaceOver m (Spec (.of k))).fromSpecResidueField
        (genericPoint (projectiveSpaceOver m (Spec (.of k)))) := by
    have e1 : V.ι ≫ ι = a0 ≫ graphSection hG :=
      eq_comp_graphSection hG (V.ι ≫ ι) a0 (by rw [ha0, Category.assoc])
    have e2 := graphSection_comp_q hG
    calc _ = a0 ≫ graphSection hG ≫ q := by rw [e2]
      _ = V.ι ≫ ι ≫ q := by rw [← Category.assoc, ← e1, Category.assoc]
      _ = _ := by rw [hι, Scheme.Hom.fiber_fac]; simp [b0]
  rw [← Category.assoc, h2, Category.assoc] at h1
  haveI : Epi b0 := epi_of_nonempty_toSpecField b0
  exact ((cancel_epi b0).1 h1).symm

theorem RatioData.graph_eq (T : Scheme.{u}) (a : T ⟶ (baseFreeOpen (L := tensorPowModule X L₀ (d : ℤ))
      (fun i => KLOS.Bertini.sec (τ i)) : Scheme.{u}))
    (b : T ⟶ Spec (.of (genK k m)))
    (hab : (a ≫ (baseFreeOpen (L := tensorPowModule X L₀ (d : ℤ))
      (fun i => KLOS.Bertini.sec (τ i))).ι) ≫ f = b ≫ Spec.map (CommRingCat.ofHom (algebraMap k (genK k m))))
    (h : ∃ g : T ⟶ modelZ τ D.t, g ≫ (modelIdeal τ D.t).subschemeι =
      pullback.lift (a ≫ (baseFreeOpen (L := tensorPowModule X L₀ (d : ℤ))
        (fun i => KLOS.Bertini.sec (τ i))).ι) b hab) :
    a ≫ graphMap (L := tensorPowModule X L₀ (d : ℤ)) (fun i => KLOS.Bertini.sec (τ i)) f =
      b ≫ (projectiveSpaceOver m (Spec (.of k))).fromSpecResidueField
        (genericPoint (projectiveSpaceOver m (Spec (.of k)))) := by
  obtain ⟨π, hπ⟩ := h
  have h1 := comp_graphMap_toIntegral_eq τ D.t a b hab π hπ
  rw [D.homOfCoords_eq hX hm hdim hL₀ hd hfin hred hG hq] at h1
  refine pullback.hom_ext ?_ ?_
  · have e1 : graphMap (L := tensorPowModule X L₀ (d : ℤ)) (fun i => KLOS.Bertini.sec (τ i)) f ≫
        pullback.fst (terminal.from (Spec (.of k)))
          (terminal.from (projectiveSpaceAtUniverse.{u} m)) =
        (baseFreeOpen (L := tensorPowModule X L₀ (d : ℤ))
          (fun i => KLOS.Bertini.sec (τ i))).ι ≫ f :=
      Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst _ _ _
    have e2 := specMap_algebraMap_genK k m
    show (a ≫ graphMap _ f) ≫ pullback.fst _ _ = (b ≫ _) ≫ pullback.fst _ _
    rw [Category.assoc, e1, Category.assoc]
    have e3 : (projectiveSpaceOver m (Spec (.of k))).fromSpecResidueField
        (genericPoint (projectiveSpaceOver m (Spec (.of k)))) ≫
        pullback.fst (terminal.from (Spec (.of k)))
          (terminal.from (projectiveSpaceAtUniverse.{u} m)) =
        Spec.map (CommRingCat.ofHom (algebraMap k (genK k m))) := e2.symm
    rw [e3]
    exact hab
  · simpa using h1

/-- **(Leaf 3, isomorphism off the base locus.)**  `π` is an isomorphism over `Z ∖ B_K`:
by `hG.isIso_over`, `p` is an isomorphism over `U = X ∖ B`, so `p⁻¹(U)_η ≅ U_K`, and
`F ∖ E ≅ (the graph of φ_U over η) = Z ∖ B_K` since on `U_K` the equations `τᵢ = tᵢ τ₀` are exactly
the equations of the graph `Γ_{φ_U} ⊆ U × ℙᵐ` at the point `η` (using `hG.compat`).  Assembled from
`RatioData.graph_eq` by `isIso_restrict_of_graph_eq`. -/
theorem RatioData.iso :
    IsIso (D.π ∣_ (⟨(modelBase τ D.t)ᶜ, (isClosed_modelBase τ D.t).isOpen_compl⟩ :
      (modelZ τ D.t).Opens)) := by
  haveI : Mono (modelIdeal τ D.t).subschemeι :=
    SurjectiveOnStalks.mono_of_injective (Scheme.Hom.isEmbedding _).injective
  have key := isIso_restrict_of_graph_eq hG
    ((projectiveSpaceOver m (Spec (.of k))).fromSpecResidueField
        (genericPoint (projectiveSpaceOver m (Spec (.of k)))))
    (Spec.map (CommRingCat.ofHom (algebraMap k (genK k m))))
    (specMap_algebraMap_genK k m).symm (modelIdeal τ D.t).subschemeι this D.π D.comp
    (fun T a b hab h => D.graph_eq hX hm hdim hL₀ hd hfin hred hG hq T a b hab h)
  have hV : (⟨(modelBase τ D.t)ᶜ, (isClosed_modelBase τ D.t).isOpen_compl⟩ :
      (modelZ τ D.t).Opens) = ((modelIdeal τ D.t).subschemeι ≫
        pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k (genK k m))))) ⁻¹ᵁ
        baseFreeOpen (L := tensorPowModule X L₀ (d : ℤ)) (fun i => KLOS.Bertini.sec (τ i)) :=
    TopologicalSpace.Opens.ext rfl
  rw [hV]
  exact key

/-- **(Leaf 4, density.)**  `π⁻¹(Z ∖ B_K)` is dense in `F`: its complement is `E ∩ F`, and `E` is
nowhere dense in the integral `X'` (`p` is an iso over the dense open `U`, `hG.isIso_over`; `U ≠ ∅`
as `B` is finite of codimension `≥ 2`) while the generic fibre `F` of the dominant `q` is
dense-in-the-generizing sense: `F → X'` is the inclusion of the set of points specialising from the
generic point of `X'`.  Size: small-medium. -/
theorem RatioData.dense :
    Dense ((fun x => D.π x) ⁻¹' (modelBase τ D.t)ᶜ) := by
  haveI : IsIntegral X := hX.isIntegral
  haveI : IsLocallyNoetherian X := hX.isLocallyNoetherian
  haveI := hG.isIntegral
  have h3 : 3 ≤ topologicalKrullDim X := by
    rw [hdim]; exact_mod_cast (by omega : 3 ≤ m + 1)
  obtain ⟨u, hu⟩ := KLOS.Ji.baseFreeOpen_nonempty_of_finite'
    (fun i => KLOS.Bertini.sec (τ i)) hX h3 hfin
  set ξ : X' := genericPoint X'
  have hξ : IsGenericPoint ξ (Set.univ : Set X') := genericPoint_spec X'
  -- ξ lies over the generic point of ℙᵐ
  have hqξ : q ξ = genericPoint _ := by
    have := hξ.image q.continuous
    have hc : closure (q '' Set.univ) = Set.univ := by
      have : DenseRange q := hq.denseRange
      simpa [DenseRange, Set.image_univ] using this.closure_eq
    rw [hc] at this
    exact this.eq (genericPoint_spec _)
  -- ξ lies over `U`
  have hpξ : p ξ ∈ (baseFreeOpen (fun i => KLOS.Bertini.sec (τ i)) : Set X) := by
    haveI := hG.isIso_over
    have hsurj : Function.Surjective (p ∣_ baseFreeOpen (fun i => KLOS.Bertini.sec (τ i))) :=
      (inferInstance : Surjective _).surj
    obtain ⟨y, hy⟩ := hsurj ⟨u, hu⟩
    have hy' : p y.1 = u := by
      have := congrArg Subtype.val hy
      rwa [morphismRestrict_base_coe] at this
    have hopen : IsOpen (p ⁻¹' (baseFreeOpen (fun i => KLOS.Bertini.sec (τ i)) : Set X)) :=
      (baseFreeOpen (fun i => KLOS.Bertini.sec (τ i))).2.preimage p.continuous
    exact (hξ.mem_open_set_iff hopen).mpr ⟨y.1, trivial, by simpa [hy'] using hu⟩
  obtain ⟨w, hw⟩ : ξ ∈ Set.range (q.fiberι (genericPoint _)) := by
    rw [Scheme.Hom.range_fiberι]; exact hqξ
  have e : D.π ≫ (modelIdeal τ D.t).subschemeι ≫ Lefschetz.bcProj f (genK k m) =
      q.fiberι (genericPoint _) ≫ p := by
    rw [← Category.assoc, D.comp]
    exact pullback.lift_fst _ _ _
  have hwmem : w ∈ (fun x => D.π x) ⁻¹' (modelBase τ D.t)ᶜ := by
    intro hb
    have h1 : Lefschetz.bcProj f (genK k m) ((modelIdeal τ D.t).subschemeι (D.π w)) ∈
        baseLocus (L := tensorPowModule X L₀ (d : ℤ)) (fun i => KLOS.Bertini.sec (τ i)) := hb
    have h2 := congrArg (fun g => g w) e
    simp only [Scheme.Hom.comp_apply] at h2
    rw [h2, hw] at h1
    exact hpξ h1
  have hcl : closure ({w} : Set (q.fiber (genericPoint _))) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    rw [← specializes_iff_mem_closure]
    refine (q.fiberι (genericPoint _)).isEmbedding.isInducing.specializes_iff.mp ?_
    rw [hw]; exact genericPoint_specializes _
  intro y
  have : y ∈ closure ({w} : Set (q.fiber (genericPoint _))) := hcl ▸ Set.mem_univ y
  exact closure_mono (Set.singleton_subset_iff.mpr hwmem) this

end Model

end KLOS.Ji.GC

end
