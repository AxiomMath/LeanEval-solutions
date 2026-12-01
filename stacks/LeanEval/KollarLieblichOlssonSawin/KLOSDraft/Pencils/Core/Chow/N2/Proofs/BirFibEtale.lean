module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Proofs.BirFibDenseOpen
public import StacksFrontier.AlgebraicGeometry.Morphisms.DifferentialsAndValuative.EtaleFlatUnramified
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Properties
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FiniteOverDenseOpen
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.DenseFlatLocus

set_option maxSynthPendingDepth 3

/-!
# Birational fibres, step 2': a dense open over which `χ` is finite étale
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N2.BirFib

variable {k : Type u} [Field k]

/-- A morphism of schemes over `Spec k` with quasi-compact source, and target of finite type over
`k`, is quasi-compact.  (The target is noetherian, hence quasi-separated, so
`QuasiCompact.of_comp` applies.) -/
theorem quasiCompact_of_comp {V X : Scheme.{u}} (gV : V ⟶ Spec (.of k))
    (gX : X ⟶ Spec (.of k)) [LocallyOfFiniteType gX] [QuasiCompact gX] [QuasiCompact gV]
    (χ : V ⟶ X) (hχ : χ ≫ gX = gV) : QuasiCompact χ := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian gX
  have : QuasiSeparatedSpace X := inferInstance
  have : QuasiSeparated gX := inferInstance
  subst hχ
  exact QuasiCompact.of_comp χ gX

/-- A local-at-target property for `f ∣_ V` passes to `f ∣_ U` for `U ≤ V`. -/
theorem prop_restrict_of_le' {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] {X Y : Scheme.{u}} (f : X ⟶ Y) {V U : Y.Opens} (hUV : U ≤ V)
    (h : P (f ∣_ V)) : P (f ∣_ U) := by
  have h1 : P ((f ∣_ V) ∣_ (V.ι ⁻¹ᵁ U)) := P.of_isPullback (isPullback_morphismRestrict (f ∣_ V) (V.ι ⁻¹ᵁ U)).flip h
  have h2 : V.ι ''ᵁ (V.ι ⁻¹ᵁ U) = U := by
    ext x
    simp only [Scheme.Hom.coe_image, Set.mem_image, Scheme.Hom.coe_preimage, Set.mem_preimage,
      SetLike.mem_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hUV hx⟩, hx, rfl⟩
  have h3 := (MorphismProperty.arrow_mk_iso_iff P (morphismRestrictRestrict f V (V.ι ⁻¹ᵁ U))).mp h1
  rwa [h2] at h3

/-- Combine `exists_dense_open_finite_flat` and `exists_open_unramified`: `χ` is finite étale over
a dense open `U ⊆ X`.  (Let `U₁` be the dense open of `exists_dense_open_finite_flat` and `W ⊆ V`
the open of `exists_open_unramified`. Since `χ ∣_ U₁` is finite, it is closed, so the image of
`(V ∖ W) ∩ χ⁻¹ U₁` is closed in `U₁`; it misses the generic point `η_X` because the only point
over `η_X` is `η_V ∈ W`.  Put `U := U₁ ∖` (that image); then `χ⁻¹ U ⊆ W`, so `χ ∣_ U` is
unramified, being a restriction of the unramified `W.ι ≫ χ`; finiteness, flatness and finite
presentation restrict from `U₁`; `Etale` is flat + unramified + loc. finite presentation.) -/
theorem exists_dense_open_finite_etale [CharZero k] {V X : Scheme.{u}} (gV : V ⟶ Spec (.of k))
    (gX : X ⟶ Spec (.of k)) [IsIntegral V] [IsIntegral X] [LocallyOfFiniteType gV]
    [QuasiCompact gV] [LocallyOfFiniteType gX] [QuasiCompact gX] (χ : V ⟶ X)
    (hχ : χ ≫ gX = gV) [IsDominant χ]
    (hgen : ∀ x : V, χ x = genericPoint X → x = genericPoint V) :
    ∃ U : X.Opens, Dense (U : Set X) ∧ IsFinite (χ ∣_ U) ∧ Etale (χ ∣_ U) := by
  have hQC : QuasiCompact χ := quasiCompact_of_comp gV gX χ hχ
  have hLFT : LocallyOfFiniteType χ := by
    have : LocallyOfFiniteType (χ ≫ gX) := by rw [hχ]; infer_instance
    exact locallyOfFiniteType_of_comp χ gX
  obtain ⟨U1, hd1, hfin, hfl, hlfp⟩ := exists_dense_open_finite_flat χ hgen
  obtain ⟨W, hW, hunr⟩ := exists_open_unramified gV gX χ hχ hgen
  have hη1 : genericPoint X ∈ (U1 : Set X) := by
    rw [(genericPoint_spec X).mem_open_set_iff U1.isOpen]
    obtain ⟨y, hy⟩ := hd1.nonempty
    exact ⟨y, trivial, hy⟩
  have hcl : IsClosedMap (χ ∣_ U1) := by
    have := hfin
    exact Scheme.Hom.isClosedMap (χ ∣_ U1)
  let T : Set (χ ⁻¹ᵁ U1) := {x | x.1 ∉ W}
  have hT : IsClosed T := by
    have : IsClosed ((W : Set V)ᶜ) := W.isOpen.isClosed_compl
    exact this.preimage (χ ⁻¹ᵁ U1).ι.continuous
  have hC : IsClosed ((χ ∣_ U1) '' T) := hcl _ hT
  let O : U1.toScheme.Opens := ⟨((χ ∣_ U1) '' T)ᶜ, hC.isOpen_compl⟩
  let U : X.Opens := U1.ι ''ᵁ O
  have hUle : U ≤ U1 := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  have hUmem : ∀ x : X, x ∈ U ↔ ∃ y : U1, y ∈ O ∧ y.1 = x := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
  have hηU : genericPoint X ∈ U := by
    rw [hUmem]
    refine ⟨⟨_, hη1⟩, ?_, rfl⟩
    rintro ⟨x, hx, hxe⟩
    have h1 : χ x.1 = genericPoint X := by
      have := congrArg Subtype.val hxe
      simpa using this
    exact hx (hgen _ h1 ▸ hW)
  have hdense : Dense (U : Set X) := by
    rw [dense_iff_closure_eq]
    refine Set.eq_univ_of_univ_subset ?_
    rw [← (genericPoint_spec X).def]
    exact closure_mono (Set.singleton_subset_iff.2 hηU)
  have hpre : χ ⁻¹ᵁ U ≤ W := by
    intro x hx
    by_contra hxW
    obtain ⟨y, hy, hyx⟩ := (hUmem _).1 hx
    have hxU1 : x ∈ χ ⁻¹ᵁ U1 := by
      show χ x ∈ U1
      exact hUle hx
    refine hy ⟨⟨x, hxU1⟩, hxW, ?_⟩
    apply Subtype.ext
    rw [hyx]
    have h := congrArg (fun g : (χ ⁻¹ᵁ U1).toScheme ⟶ X => g ⟨x, hxU1⟩)
      (morphismRestrict_ι χ U1)
    exact h
  refine ⟨U, hdense, prop_restrict_of_le' (P := @IsFinite) χ hUle hfin, ?_⟩
  have hfl' : Flat (χ ∣_ U) := prop_restrict_of_le' (P := @Flat) χ hUle hfl
  have hlfp' : LocallyOfFinitePresentation (χ ∣_ U) :=
    prop_restrict_of_le' (P := @LocallyOfFinitePresentation) χ hUle hlfp
  have hun : Unramified (χ ∣_ U) := by
    have hle : (χ ⁻¹ᵁ U).ι ≫ χ = (IsOpenImmersion.lift W.ι (χ ⁻¹ᵁ U).ι
        (by
          rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
          exact hpre)) ≫ W.ι ≫ χ := by
      rw [← Category.assoc, IsOpenImmersion.lift_fac]
    have h1 : Unramified ((χ ⁻¹ᵁ U).ι ≫ χ) := by
      rw [hle]
      exact MorphismProperty.comp_mem _ _ _ inferInstance hunr
    rw [← morphismRestrict_ι] at h1
    haveI := h1
    exact unramified_of_comp (χ ∣_ U) U.ι
  have : GUnramified (χ ∣_ U) := by
    rw [gUnramified_iff_locallyOfFinitePresentation_and_formallyUnramified]
    exact ⟨hlfp', ((unramified_iff_locallyOfFiniteType_and_formallyUnramified _).1 hun).2⟩
  exact (etale_iff_flat_and_gUnramified _).2 ⟨hfl', this⟩

end KLOS.Chow.N2.BirFib
