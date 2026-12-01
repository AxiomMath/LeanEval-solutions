module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cG
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.GeomAlgField

set_option maxSynthPendingDepth 3

/-!
# Decomposition of the surjectivity step (L3c)

`poincare_surjective'` has the same statement as `R2.poincare_surjective`.  NOTE: the
hypotheses of that statement (degree `0`, additivity and injectivity on `L`-points of the single
point `β`) are too weak to be used: the bound `s` is chosen before `β`, so a proof must produce `s`
from geometric information alone.  The proof here therefore ignores them and goes through

* `poincare_geom_iso` (G) : for **algebraically closed** `M` and `β : B → M` with `β(s) ≠ 0`,
  `cls_β` is an additive bijection onto `Pic⁰(T_β)` (injective homomorphism of abelian varieties of the
  same dimension `g` = genus of the fibres, hence an isomorphism; needs the morphism-level
  classifying map `𝒥 → Pic⁰_{T/A'}`, i.e. relative Picard / Pless.Main and `FibreDegree`/`Dim`);
* `poincare_descent` (D) : a point `x ∈ Pic⁰(T_L)` whose pullback to the algebraic closure `M` is hit
  by the bijective `cls_{β̄}` is hit by `cls_β` (Galois descent of `𝒥(M)`, `Pic(T_L) ↪ Pic(T_M)` since
  `T_L` has the `L`-point `σ∘β`).  **Char `p` caveat**: for imperfect `L` this needs `cls` to be an
  isomorphism of schemes, not just bijective on `M`-points; in the intended char `0` setting it is
  fine.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

universe u

namespace KLOS.Neron.Spec.R2

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- **(G) Geometric bijectivity** over algebraically closed fields, outside `V(s)`. -/
theorem poincare_geom_iso (h : Setting k U T j π) {f' : k[X]} {c' : Chart (j ≫ P1.toSpec k) f'}
    {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (P : PoincareData c' π 𝒥) :
    ∃ s : Localization.Away f', s ≠ 0 ∧
      ∀ {M : Type u} [Field M] [IsAlgClosed M] (β : P.cov.B →+* M),
        β (algebraMap (Localization.Away f') P.cov.B s) ≠ 0 →
        (∀ b, cls c' π 𝒥 P.PB β b ∈
          picDegZero (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)))) ∧
        (∀ b b', cls c' π 𝒥 P.PB β (b * b') = cls c' π 𝒥 P.PB β b + cls c' π 𝒥 P.PB β b') ∧
        Function.Injective (cls c' π 𝒥 P.PB β) ∧
        ∀ x ∈ picDegZero (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B))),
          ∃ b, cls c' π 𝒥 P.PB β b = x :=
  poincare_geom_iso_of_leaves h P

section Descent

open KLOS.Neron.Spec KLOS.MordellWeil.Weak.Spreading Stacks.SheafOfModules

variable {A : Type u} [CommRing A]

/-- Naturality of the classifying map `cls` in the field `L` (with the target point presented by an
equation). -/
theorem cls_natural {f : k[X]} {p : U ⟶ Spec (CommRingCat.of k)} (c : Chart p f)
    (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj 𝒥]
    {R : Type u} [CommRing R] [Algebra (Localization.Away f) R]
    (PB : (prodScheme c π 𝒥 R).picardGroup) {L L' : Type u} [Field L] [Field L']
    (β : R →+* L) (ρ : L →+* L') (β'' : R →+* L') (hβ'' : ρ.comp β = β'')
    (h : ρ.comp (β.comp (algebraMap (Localization.Away f) R)) =
      β''.comp (algebraMap (Localization.Away f) R))
    (b : PtsAt 𝒥 (β.comp (algebraMap (Localization.Away f) R))) :
    cls c π 𝒥 PB β'' (PtsAt.map 𝒥 ρ h b) =
      pullbackPicardHom (baseFibreMap c π ρ h) (cls c π 𝒥 PB β b) := by
  subst hβ''
  unfold cls
  rw [← pullbackPicardHom_comp_apply]
  have key : baseFibreMap c π ρ h ≫ clsMap c π 𝒥 β b =
      clsMap c π 𝒥 (ρ.comp β) (PtsAt.map 𝒥 ρ h b) := by
    have e1 : ∀ (β : R →+* L) b, clsMap c π 𝒥 β b ≫ pullback.fst _ _ = clsAux c π β :=
      fun _ _ => pullback.lift_fst _ _ _
    have e2 : ∀ (β : R →+* L) b, clsMap c π 𝒥 β b ≫ pullback.snd _ _ =
        baseFibreπ c π (β.comp (algebraMap (Localization.Away f) R)) ≫
          ((restrictPts 𝒥 β).symm b).left := fun _ _ => pullback.lift_snd _ _ _
    have e3 : ∀ (β : R →+* L), clsAux c π β ≫ pullback.fst _ _ =
        baseFibreι c π (β.comp (algebraMap (Localization.Away f) R)) :=
      fun _ => pullback.lift_fst _ _ _
    have e4 : ∀ (β : R →+* L), clsAux c π β ≫ pullback.snd _ _ =
        baseFibreπ c π (β.comp (algebraMap (Localization.Away f) R)) ≫
          Spec.map (CommRingCat.ofHom β) := fun _ => pullback.lift_snd _ _ _
    have e1' : ∀ (β : R →+* L') b, clsMap c π 𝒥 β b ≫ pullback.fst _ _ = clsAux c π β :=
      fun _ _ => pullback.lift_fst _ _ _
    have e2' : ∀ (β : R →+* L') b, clsMap c π 𝒥 β b ≫ pullback.snd _ _ =
        baseFibreπ c π (β.comp (algebraMap (Localization.Away f) R)) ≫
          ((restrictPts 𝒥 β).symm b).left := fun _ _ => pullback.lift_snd _ _ _
    have e3' : ∀ (β : R →+* L'), clsAux c π β ≫ pullback.fst _ _ =
        baseFibreι c π (β.comp (algebraMap (Localization.Away f) R)) :=
      fun _ => pullback.lift_fst _ _ _
    have e4' : ∀ (β : R →+* L'), clsAux c π β ≫ pullback.snd _ _ =
        baseFibreπ c π (β.comp (algebraMap (Localization.Away f) R)) ≫
          Spec.map (CommRingCat.ofHom β) := fun _ => pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc]
        rw [← Category.assoc (clsMap c π 𝒥 β b), e1, ← Category.assoc (clsMap c π 𝒥 (ρ.comp β) _),
          e1', e3, e3', baseFibreMap_ι]
      · simp only [Category.assoc]
        rw [← Category.assoc (clsMap c π 𝒥 β b), e1, ← Category.assoc (clsMap c π 𝒥 (ρ.comp β) _),
          e1', e4, e4', ← Category.assoc, baseFibreMap_π, Category.assoc, ← Spec.map_comp]
        rfl
    · simp only [Category.assoc]
      rw [e2, e2', ← Category.assoc, baseFibreMap_π, Category.assoc]
      set w := (restrictPts 𝒥 β).symm b with hw
      have hm := restrictPts_map (R₂ := R) (𝒢 := 𝒥) (ψ := β) (ψ' := ρ.comp β) ρ rfl w
      have hb : restrictPts 𝒥 β w = b := by simp [hw]
      rw [hb] at hm
      have hs : (restrictPts 𝒥 (ρ.comp β)).symm (PtsAt.map 𝒥 ρ h b) =
          PtsAt.map (restrictGrpObj R 𝒥) ρ rfl w := by
        rw [MulEquiv.symm_apply_eq]
        exact hm.symm
      rw [hs]
      rfl
  rw [key]

/-- Pullback of classes `Pic(T_L) → Pic(T_M)` along `baseFibreMap` is injective for a field
extension `L ⊆ M` (`T_L` is a smooth projective geometrically connected curve, hence geometrically
integral and proper: if `𝓛_M ≅ 𝒪`, then `H⁰(𝓛) ⊗ M = H⁰(𝓛_M) ≠ 0` gives a section `s ≠ 0` of `𝓛`
whose pullback is nowhere vanishing, so `s` is nowhere vanishing by faithful flatness). -/
theorem pic_baseFibreMap_injective [CharZero k] (h : Setting k U T j π) {f' : k[X]}
    (c' : Chart (j ≫ P1.toSpec k) f') {L M : Type u} [Field L] [Field M]
    (ψ : Localization.Away f' →+* L) (ρ : L →+* M) (ψ' : Localization.Away f' →+* M)
    (hψ : ρ.comp ψ = ψ') :
    Function.Injective (pullbackPicardHom (baseFibreMap c' π ρ hψ)) := by
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  exact injective_pullbackPicardHom_baseFibreMap c' π ρ hψ

/-- Base change along a field extension preserves degree `0` classes. -/
theorem picDegZero_baseFibreMap [CharZero k] (h : Setting k U T j π) {f' : k[X]}
    (c' : Chart (j ≫ P1.toSpec k) f') {L M : Type u} [Field L] [Field M]
    (ψ : Localization.Away f' →+* L) (ρ : L →+* M) (ψ' : Localization.Away f' →+* M)
    (hψ : ρ.comp ψ = ψ') (x : (baseFibre c' π ψ).picardGroup)
    (hx : x ∈ picDegZero (baseFibreπ c' π ψ)) :
    pullbackPicardHom (baseFibreMap c' π ρ hψ) x ∈ picDegZero (baseFibreπ c' π ψ') := by
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  haveI : SmoothOfRelativeDimension 1 π := h.smooth
  exact pullback_mem_picDegZero c' π ρ hψ x hx

section FixedField

open KLOS.Chow.N1.GeomAlg

theorem fixed_alg {L M : Type*} [Field L] [Field M] [CharZero M] [IsAlgClosed M] [Algebra L M]
    (x : M) (hx : IsAlgebraic L x) (hfix : ∀ σ : M ≃ₐ[L] M, σ x = x) :
    x ∈ Set.range (algebraMap L M) := by
  by_contra hno
  haveI : CharZero L := (algebraMap L M).charZero
  have hint : IsIntegral L x := hx.isIntegral
  have hdeg : 1 < (minpoly L x).natDegree := by
    by_contra h
    have h1 : (minpoly L x).natDegree = 1 := le_antisymm (not_lt.mp h) (minpoly.natDegree_pos hint)
    exact hno ⟨_, (minpoly.natDegree_eq_one_iff.mp h1).choose_spec⟩
  have hsep : (minpoly L x).Separable := (minpoly.irreducible hint).separable
  have hcard : Multiset.card ((minpoly L x).aroots M) = (minpoly L x).natDegree :=
    IsAlgClosed.card_aroots_eq_natDegree
  have hnd : ((minpoly L x).aroots M).Nodup := nodup_roots (hsep.map)
  obtain ⟨x', hx'm, hx'ne⟩ : ∃ x' ∈ (minpoly L x).aroots M, x' ≠ x := by
    by_contra hall
    have hall' : ∀ a ∈ (minpoly L x).aroots M, a = x := fun a ha => by
      by_contra h; exact hall ⟨a, ha, h⟩
    have : ((minpoly L x).aroots M) = Multiset.replicate (Multiset.card ((minpoly L x).aroots M)) x :=
      Multiset.eq_replicate_card.mpr hall'
    rw [this] at hnd
    have := List.nodup_replicate.mp hnd
    omega
  let E := IntermediateField.adjoin L {x}
  haveI := IntermediateField.adjoin.finiteDimensional hint
  haveI : Algebra.IsAlgebraic L E := Algebra.IsAlgebraic.of_finite L E
  let τ : E →ₐ[L] M := E.val
  have hxE : x ∈ ({x} : Set M) := rfl
  let xE : E := ⟨x, IntermediateField.subset_adjoin L _ hxE⟩
  let τ' : E →ₐ[L] M := (IntermediateField.algHomAdjoinIntegralEquiv L hint).symm ⟨x', hx'm⟩
  have hτ' : τ' xE = x' := by
    exact IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen L hint ⟨x', hx'm⟩
  obtain ⟨σ, hσ⟩ := exists_algEquiv_of_algHom (k := L) (Ω := M) E τ τ'
  have := hσ xE
  rw [hτ'] at this
  exact hx'ne (this.symm.trans (hfix σ))


theorem fixed_trans {L M : Type*} [Field L] [Field M] [CharZero M] [IsAlgClosed M] [Algebra L M]
    (x : M) (hx : Transcendental L x) :
    ∃ σ : M ≃ₐ[L] M, σ x ≠ x := by
  have hind : AlgebraicIndepOn L id ({x} : Set M) := by
    exact algebraicIndependent_unique_type_iff.mpr hx
  obtain ⟨s, hxs, hs⟩ := exists_isTranscendenceBasis_superset hind
  haveI := IsAlgClosed.isAlgClosure_of_transcendence_basis (R := L) (Subtype.val : s → M) hs
  let i0 : s := ⟨x, hxs rfl⟩
  classical
  let ν : MvPolynomial s L →ₐ[L] MvPolynomial s L :=
    MvPolynomial.aeval (fun i => if i = i0 then -MvPolynomial.X i else MvPolynomial.X i)
  have hνν : ν.comp ν = AlgHom.id L _ := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases h : i = i0 <;> simp [ν, h]
  let νe : MvPolynomial s L ≃ₐ[L] MvPolynomial s L := AlgEquiv.ofAlgHom ν ν hνν hνν
  let eA : Algebra.adjoin L (Set.range (Subtype.val : s → M)) ≃ₐ[L]
      Algebra.adjoin L (Set.range (Subtype.val : s → M)) :=
    (hs.1.aevalEquiv.symm.trans νe).trans hs.1.aevalEquiv
  let e := eA.toRingEquiv
  let σr := IsAlgClosure.equivOfEquiv M M e
  have hσ : ∀ a, σr (algebraMap _ M a) = algebraMap _ M (e a) :=
    fun a => IsAlgClosure.equivOfEquiv_algebraMap M M e a
  let a0 : Algebra.adjoin L (Set.range (Subtype.val : s → M)) :=
    ⟨x, Algebra.subset_adjoin ⟨i0, rfl⟩⟩
  have hea0 : eA a0 = -a0 := by
    have h1 : hs.1.aevalEquiv.symm a0 = MvPolynomial.X i0 := by
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      simp [a0, i0]
    simp only [eA, AlgEquiv.trans_apply, h1]
    have h2 : νe (MvPolynomial.X i0) = -MvPolynomial.X i0 := by simp [νe, ν]
    rw [h2, map_neg]
    congr 1
    rw [← h1]
    exact AlgEquiv.apply_symm_apply _ _
  refine ⟨AlgEquiv.ofRingEquiv (f := σr) fun c => ?_, ?_⟩
  · have h1 : algebraMap L M c = algebraMap _ M (algebraMap L (Algebra.adjoin L (Set.range (Subtype.val : s → M))) c) :=
      (IsScalarTower.algebraMap_apply L _ M c)
    rw [h1, hσ]
    congr 1
    exact eA.commutes c
  · show σr x ≠ x
    have hx0 : x = algebraMap _ M a0 := rfl
    rw [hx0, hσ]
    show algebraMap _ M (eA a0) ≠ algebraMap _ M a0
    rw [hea0, map_neg]
    intro h
    have : (algebraMap _ M a0) = 0 := by
      have h2 : (2 : M) * algebraMap _ M a0 = 0 := by linear_combination -h
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 two_ne_zero
      · exact h3
    exact hx (by
      rw [← hx0] at this
      rw [this]
      exact isAlgebraic_zero)


theorem fixed_field_alg_closed {L M : Type*} [Field L] [Field M] [CharZero M] [IsAlgClosed M]
    (ρ : L →+* M) (x : M) (hfix : ∀ τ : M ≃+* M, τ.toRingHom.comp ρ = ρ → τ x = x) :
    x ∈ Set.range ρ := by
  letI : Algebra L M := ρ.toAlgebra
  have hf : ∀ σ : M ≃ₐ[L] M, σ x = x := fun σ =>
    hfix σ.toRingEquiv (RingHom.ext fun a => σ.commutes a)
  by_cases hx : IsAlgebraic L x
  · exact fixed_alg x hx hf
  · obtain ⟨σ, hσ⟩ := fixed_trans x hx
    exact absurd (hf σ) hσ

end FixedField

/-- **Galois descent of points of `𝒥`** (char `0`): a point `b ∈ 𝒥(M)` of the base change to an
algebraically closed `M ⊇ L` which is fixed by every `L`-automorphism of `M` comes from `𝒥(L)`.
(The fixed field of `Aut(M/L)` is `L` as `M` is algebraically closed of char `0`; the image point
`y ∈ 𝒥` of `b` then has `κ(y) → M` landing in the fixed field `L`.) -/
theorem pts_descent {A : Type u} [CommRing A]
    (𝒥 : Over (Spec (CommRingCat.of A))) [GrpObj 𝒥]
    {L M : Type u} [Field L] [Field M] [CharZero M] [IsAlgClosed M] (ψ : A →+* L) (ρ : L →+* M)
    (b : PtsAt 𝒥 (ρ.comp ψ))
    (hb : ∀ (τ : M ≃+* M) (hτ : τ.toRingHom.comp ρ = ρ),
      PtsAt.map 𝒥 τ.toRingHom (by rw [← RingHom.comp_assoc, hτ]) b = b) :
    ∃ b₀ : PtsAt 𝒥 ψ, PtsAt.map 𝒥 ρ rfl b₀ = b := by
  obtain ⟨y, hy⟩ : ∃ y, b.left (IsLocalRing.closedPoint ↑(CommRingCat.of M)) = y := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ := exists_factor_residueField M b.left y hy
  have hrange : ∀ a, φ.hom a ∈ Set.range ρ := by
    intro a
    apply fixed_field_alg_closed ρ
    intro τ hτ
    have h1 := congrArg (fun z => z.left) (hb τ hτ)
    simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, ptsHom,
      Over.homMk_left] at h1
    rw [hφ, ← Category.assoc, ← Spec.map_comp] at h1
    have h2 := (cancel_mono (𝒥.left.fromSpecResidueField y)).1 h1
    have h3 := Spec.map_injective h2
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h3) a
  let e := RingEquiv.ofBijective ρ.rangeRestrict
    ⟨fun a b h => ρ.injective (congrArg Subtype.val h), ρ.rangeRestrict_surjective⟩
  let φ0 : 𝒥.left.residueField y →+* L :=
    e.symm.toRingHom.comp (φ.hom.codRestrict ρ.range (fun a => hrange a))
  have hφ0 : ∀ a, ρ (φ0 a) = φ.hom a := fun a => by
    have := e.apply_symm_apply (φ.hom.codRestrict ρ.range (fun a => hrange a) a)
    exact congrArg Subtype.val this
  have hcomp : Spec.map (CommRingCat.ofHom ρ) ≫ (Spec.map (CommRingCat.ofHom φ0) ≫
      𝒥.left.fromSpecResidueField y) = b.left := by
    rw [hφ, ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext a
    exact hφ0 a
  have hw : (Spec.map (CommRingCat.ofHom φ0) ≫ 𝒥.left.fromSpecResidueField y) ≫ 𝒥.hom =
      Spec.map (CommRingCat.ofHom ψ) := by
    have hbw := Over.w b
    simp only [Over.mk_hom] at hbw
    rw [← hcomp] at hbw
    have hcomm : Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom ψ) =
        Spec.map (CommRingCat.ofHom (ρ.comp ψ)) := by
      rw [← Spec.map_comp]; rfl
    haveI : Epi (Spec.map (CommRingCat.ofHom ρ)) := inferInstance
    rw [← cancel_epi (Spec.map (CommRingCat.ofHom ρ)), hcomm, ← hbw]
    simp only [Category.assoc]
  refine ⟨Over.homMk (Spec.map (CommRingCat.ofHom φ0) ≫ 𝒥.left.fromSpecResidueField y) hw, ?_⟩
  apply Over.OverMorphism.ext
  simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, ptsHom,
    Over.homMk_left]
  exact hcomp

/-- **(D) Descent** from an algebraically closed field `M ⊇ L` to `L`.

NOTE: compared to the first version of this statement, `hinjM` (injectivity of `cls_β̄`, which
`poincare_geom_iso` supplies) and the `Setting` hypothesis `h` were added: without injectivity on
`M`-points Galois descent of `b` is impossible, and without `h` the fibres need not be
geometrically integral (so `Pic(T_L) ↪ Pic(T_M)` fails). -/
theorem poincare_descent [CharZero k] (h : Setting k U T j π) {f' : k[X]}
    {c' : Chart (j ≫ P1.toSpec k) f'}
    {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (P : PoincareData c' π 𝒥)
    {L M : Type u} [Field L] [Field M] [IsAlgClosed M] (β : P.cov.B →+* L) (ρ : L →+* M)
    (hinjM : Function.Injective (cls c' π 𝒥 P.PB (ρ.comp β)))
    (hG : ∀ x ∈ picDegZero (baseFibreπ c' π
        ((ρ.comp β).comp (algebraMap (Localization.Away f') P.cov.B))),
      ∃ b, cls c' π 𝒥 P.PB (ρ.comp β) b = x) :
    ∀ x ∈ picDegZero (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B))),
      ∃ b, cls c' π 𝒥 P.PB β b = x := by
  intro x hx
  have hρψ : ρ.comp (β.comp (algebraMap (Localization.Away f') P.cov.B)) =
      (ρ.comp β).comp (algebraMap (Localization.Away f') P.cov.B) := rfl
  obtain ⟨b, hb⟩ := hG _ (picDegZero_baseFibreMap h c' _ ρ _ hρψ x hx)
  have key : ∀ τ : M ≃+* M, τ.toRingHom.comp ρ = ρ →
      τ.toRingHom.comp ((ρ.comp β).comp (algebraMap (Localization.Away f') P.cov.B)) =
        (ρ.comp β).comp (algebraMap (Localization.Away f') P.cov.B) := fun τ hτ => by
    have : τ.toRingHom.comp ((ρ.comp β).comp (algebraMap (Localization.Away f') P.cov.B)) =
      ((τ.toRingHom.comp ρ).comp β).comp (algebraMap (Localization.Away f') P.cov.B) := rfl
    rw [this, hτ]
  have hfix : ∀ (τ : M ≃+* M) (hτ : τ.toRingHom.comp ρ = ρ),
      PtsAt.map 𝒥 τ.toRingHom (key τ hτ) b = b := by
    intro τ hτ
    apply hinjM
    have hτβ : τ.toRingHom.comp (ρ.comp β) = ρ.comp β := by
      rw [show τ.toRingHom.comp (ρ.comp β) = (τ.toRingHom.comp ρ).comp β from rfl, hτ]
    have hτ' : τ.toRingHom.comp ((ρ.comp β).comp (algebraMap (Localization.Away f') P.cov.B)) =
        (ρ.comp β).comp (algebraMap (Localization.Away f') P.cov.B) := by
      rw [show τ.toRingHom.comp ((ρ.comp β).comp (algebraMap (Localization.Away f') P.cov.B)) =
        (τ.toRingHom.comp (ρ.comp β)).comp (algebraMap (Localization.Away f') P.cov.B) from rfl, hτβ]
    have e := cls_natural c' 𝒥 P.PB (ρ.comp β) τ.toRingHom (ρ.comp β) hτβ hτ' b
    have hcomp : baseFibreMap c' π τ.toRingHom hτ' ≫ baseFibreMap c' π ρ hρψ =
        baseFibreMap c' π ρ hρψ := by
      apply pullback.hom_ext
      · change _ ≫ baseFibreι c' π _ = _ ≫ baseFibreι c' π _
        rw [Category.assoc, baseFibreMap_ι, baseFibreMap_ι]
      · change _ ≫ baseFibreπ c' π _ = _ ≫ baseFibreπ c' π _
        rw [Category.assoc, baseFibreMap_π, ← Category.assoc, baseFibreMap_π, Category.assoc,
          ← Spec.map_comp]
        congr 2
        ext y
        exact DFunLike.congr_fun hτ y
    have e2 : pullbackPicardHom (baseFibreMap c' π τ.toRingHom hτ')
        (pullbackPicardHom (baseFibreMap c' π ρ hρψ) x) =
        pullbackPicardHom (baseFibreMap c' π ρ hρψ) x := by
      exact (pullbackPicardHom_comp_apply _ _ _).symm.trans
        (congrArg (fun m => pullbackPicardHom m x) hcomp)
    exact e.trans ((congrArg (pullbackPicardHom (baseFibreMap c' π τ.toRingHom hτ')) hb).trans
      (e2.trans hb.symm))
  haveI : CharZero M := charZero_of_injective_ringHom (f := ((ρ.comp β).comp
    (algebraMap (Localization.Away f') P.cov.B)).comp (algebraMap k (Localization.Away f')))
    (RingHom.injective _)
  obtain ⟨b₀, hb₀⟩ := pts_descent 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B)) ρ b hfix
  refine ⟨b₀, pic_baseFibreMap_injective h c' _ ρ _ hρψ ?_⟩
  exact (cls_natural c' 𝒥 P.PB β ρ (ρ.comp β) rfl hρψ b₀).symm.trans
    ((congrArg (cls c' π 𝒥 P.PB (ρ.comp β)) hb₀).trans hb)

end Descent

theorem poincare_surjective' [CharZero k] (h : Setting k U T j π) {f' : k[X]} {c' : Chart (j ≫ P1.toSpec k) f'}
    {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (P : PoincareData c' π 𝒥) :
    ∃ s : Localization.Away f', s ≠ 0 ∧
      ∀ {L : Type u} [Field L] (β : P.cov.B →+* L),
        β (algebraMap (Localization.Away f') P.cov.B s) ≠ 0 →
        EssFT (β.comp (algebraMap (Localization.Away f') P.cov.B)) →
        (∀ b, cls c' π 𝒥 P.PB β b ∈
          picDegZero (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)))) →
        (∀ b b', cls c' π 𝒥 P.PB β (b * b') = cls c' π 𝒥 P.PB β b + cls c' π 𝒥 P.PB β b') →
        Function.Injective (cls c' π 𝒥 P.PB β) →
        ∀ x ∈ picDegZero (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B))),
          ∃ b, cls c' π 𝒥 P.PB β b = x := by
  obtain ⟨s, hs, H⟩ := poincare_geom_iso h P
  refine ⟨s, hs, fun {L} _ β hβ _ _ _ hinj x hx => ?_⟩
  let M := AlgebraicClosure L
  have hM := H (M := M) ((algebraMap L M).comp β) (by
    simpa using (map_ne_zero_iff _ (algebraMap L M).injective).2 hβ)
  exact poincare_descent h P β (algebraMap L M) hM.2.2.1 hM.2.2.2 x hx

end KLOS.Neron.Spec.R2

end
