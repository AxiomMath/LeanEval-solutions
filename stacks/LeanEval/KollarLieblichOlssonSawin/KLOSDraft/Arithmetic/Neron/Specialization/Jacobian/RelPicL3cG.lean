module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3a
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3b
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cJac
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cG2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Kernel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.FiniteHom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.PtsSurj
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cG1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cG1d

set_option maxSynthPendingDepth 3

/-!
# Geometric bijectivity of `cls_β` over algebraically closed fields: decomposition (G)

Chosen route for `poincare_geom_iso` (see `RelPicL3c`):

1. (G1) `poincare_geom_basic`: degree `0`, additivity and injectivity of `cls_β` for `β : B → M`,
   `M` algebraically closed, `β(s) ≠ 0`.  Reduction to the `EssFT` fields of `poincare_hom_deg0` /
   `poincare_injective` (L3a/L3b).
2. (G2) `exists_classifyingData`: the morphism-level classifying map `φ : 𝒥_β → J_β` into the
   Jacobian `J_β` of the fibre `T_β` (point-free `Pic⁰`, `exists_curveAJ`), compatible with `cls_β`.
3. (G3) `classifyingData_dim_eq`: `dim 𝒥_β = dim J_β` (the genus of the fibres is constant).
4. (G4) `surjective_pts_of_injective`: an injective homomorphism of abelian varieties of the same
   dimension over an algebraically closed field is surjective on `M`-points (pure AV statement).
5. `poincare_geom_iso_of_leaves`: assembly (`aj` bijective, `cls` injective ⇒ `φ` injective on
   points ⇒ surjective ⇒ `cls` surjective onto `Pic⁰`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

universe u

namespace KLOS.Neron.Spec.R2

private theorem spec_id_eq (M : Type u) [Field M] :
    Spec.map (CommRingCat.ofHom (RingHom.id M)) = 𝟙 (Spec (CommRingCat.of M)) := by
  simp

/-- A scheme-level `M`-point of `X` as an element of `PtsAt X id`. -/
private def mkPt {M : Type u} [Field M] {X : Over (Spec (CommRingCat.of M))} [GrpObj X]
    (a : Spec (CommRingCat.of M) ⟶ X.left) (h : a ≫ X.hom = 𝟙 _) : PtsAt X (RingHom.id M) :=
  Over.homMk a (by simpa [spec_id_eq] using h)

/-- (G4) **Injective homomorphism of abelian varieties of the same dimension over an algebraically
closed field is surjective on points.**  Proof sketch: the kernel is a group scheme of finite type
whose only closed points (= `M`-points, Nullstellensatz) is `0`, hence of dimension `0` and finite
(proper); so `φ` is finite (`isFinite_left_of_finite_ker`), hence surjective by
`KLOS.AV.surjective_of_finite_of_dim_le`; a point of the target lifts to a closed point of the
fibre, whose residue field is finite over `M = M̄`. About 150 lines. -/
theorem surjective_pts_of_injective {M : Type u} [Field M] [IsAlgClosed M]
    {A B : Over (Spec (CommRingCat.of M))} [GrpObj A] [GrpObj B] [IsCommMonObj A] [IsCommMonObj B]
    [IsAbelianVariety M A] [IsAbelianVariety M B] (φ : A ⟶ B) [IsMonHom φ]
    (hinj : Function.Injective fun a : PtsAt A (RingHom.id M) => a ≫ φ)
    (hd : Stacks.Groupoids.abelianVarietyDimension A =
      Stacks.Groupoids.abelianVarietyDimension B) :
    Function.Surjective fun a : PtsAt A (RingHom.id M) => a ≫ φ := by
  have hpts : ∀ a a' : Spec (CommRingCat.of M) ⟶ A.left, a ≫ A.hom = 𝟙 _ → a' ≫ A.hom = 𝟙 _ →
      a ≫ φ.left = a' ≫ φ.left → a = a' := by
    intro a a' ha ha' h
    have := hinj (a₁ := mkPt a ha) (a₂ := mkPt a' ha')
      (Over.OverMorphism.ext (by simpa [mkPt] using h))
    exact congrArg (fun m => m.left) this
  intro y
  obtain ⟨a, ha, hab⟩ := KLOS.AV.exists_point_of_inj_of_dim_eq φ hpts hd y.left
    (by simpa [spec_id_eq] using Over.w y)
  exact ⟨mkPt a ha, Over.OverMorphism.ext (by simpa [mkPt] using hab)⟩

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

variable {f' : k[X]} {c' : Chart (j ≫ P1.toSpec k) f'}
    {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥]

/-- (G1) **Degree `0`, additivity, injectivity over algebraically closed `M`.**  Proof sketch:
`b ∈ 𝒥(M)` is defined over a finitely generated subfield `L₁ ⊂ M` containing the image of `β`
(`𝒥` locally of finite presentation), and `cls_M(b)` is the pullback of `cls_{L₁}(b)` along
`T_M → T_{L₁}`.  Apply `poincare_hom_deg0` / `poincare_injective` to `L₁` (`EssFT` over `B`);
degree is invariant under field extension (`Pless.ofSchemeDegree_picardMap_fieldObj`), and
`Pic(T_{L₁}) → Pic(T_M)` is injective (`H⁰(N) ⊗ M = H⁰(N_M)`, so a line bundle trivial over `M` has a
nowhere vanishing section over `L₁`).  Size 300–500 lines. -/
theorem poincare_geom_basic (h : Setting k U T j π) (P : PoincareData c' π 𝒥) :
    ∃ s : Localization.Away f', s ≠ 0 ∧
      ∀ {M : Type u} [Field M] [IsAlgClosed M] (β : P.cov.B →+* M),
        β (algebraMap (Localization.Away f') P.cov.B s) ≠ 0 →
        (∀ b, cls c' π 𝒥 P.PB β b ∈
          picDegZero (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)))) ∧
        (∀ b b', cls c' π 𝒥 P.PB β (b * b') = cls c' π 𝒥 P.PB β b + cls c' π 𝒥 P.PB β b') ∧
        Function.Injective (cls c' π 𝒥 P.PB β) := by
  have hf' : f' ≠ 0 := by
    rintro rfl
    have hu : IsUnit (algebraMap k[X] (Localization.Away (0 : k[X])) 0) :=
      IsLocalization.Away.algebraMap_isUnit 0
    rw [map_zero, isUnit_zero_iff] at hu
    haveI := subsingleton_of_zero_eq_one hu
    exact P.cov.ha (Subsingleton.elim _ _)
  haveI := isDomain_away hf'
  obtain ⟨s1, h1, H1⟩ := poincare_hom_deg0' h P
  obtain ⟨s2, h2, H2⟩ := poincare_injective' h P
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  haveI : SmoothOfRelativeDimension 1 π := h.smooth
  haveI : Algebra.FiniteType (Localization.Away f') P.cov.B := by
    haveI h1 : Algebra.FiniteType (Localization.Away f') (Localization.Away P.cov.a) :=
      haveI := IsLocalization.Away.finitePresentation (S := Localization.Away P.cov.a) P.cov.a
      inferInstance
    haveI h2 : Algebra.FiniteType (Localization.Away P.cov.a) P.cov.B :=
      Module.Finite.finiteType (R := Localization.Away P.cov.a) (A := P.cov.B)
    exact Algebra.FiniteType.trans (S := Localization.Away P.cov.a) h1 h2
  refine ⟨s1 * s2, mul_ne_zero h1 h2, fun {M} _ _ β hβ => ?_⟩
  simp only [map_mul, mul_ne_zero_iff] at hβ
  obtain ⟨hβ1, hβ2⟩ := hβ
  have hdeg : ∀ b, cls c' π 𝒥 P.PB β b ∈
      picDegZero (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B))) := by
    intro b
    obtain ⟨L, _, ρ, β₁, hβ, b₁, b₁', hE, hb₁, -⟩ := exists_descent_pts 𝒥 β b b
    subst hβ
    have hβ1' : β₁ (algebraMap (Localization.Away f') P.cov.B s1) ≠ 0 := fun h0 => hβ1 (by simp [h0])
    rw [cls_map c' π 𝒥 P.PB β₁ ρ b₁ b hb₁]
    exact pullback_mem_picDegZero c' π ρ _ _ ((H1 β₁ hβ1' hE).1 b₁)
  have hadd : ∀ b b', cls c' π 𝒥 P.PB β (b * b') = cls c' π 𝒥 P.PB β b + cls c' π 𝒥 P.PB β b' := by
    intro b b'
    obtain ⟨L, _, ρ, β₁, hβ, b₁, b₁', hE, hb₁, hb₁'⟩ := exists_descent_pts 𝒥 β b b'
    subst hβ
    have hβ1' : β₁ (algebraMap (Localization.Away f') P.cov.B s1) ≠ 0 := fun h0 => hβ1 (by simp [h0])
    have hmul : PtsAt.map 𝒥 ρ (RingHom.comp_assoc _ β₁ ρ).symm (b₁ * b₁') = b * b' := by
      rw [map_mul, hb₁, hb₁']
    have e1 := cls_map c' π 𝒥 P.PB β₁ ρ (b₁ * b₁') (b * b') hmul
    have e2 := cls_map c' π 𝒥 P.PB β₁ ρ b₁ b hb₁
    have e3 := cls_map c' π 𝒥 P.PB β₁ ρ b₁' b' hb₁'
    have e4 := (H1 β₁ hβ1' hE).2 b₁ b₁'
    refine e1.trans ?_
    exact (congrArg _ e4).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) e2.symm e3.symm))
  refine ⟨hdeg, hadd, fun b b' hbb => ?_⟩
  obtain ⟨L, _, ρ, β₁, hβ, b₁, b₁', hE, hb₁, hb₁'⟩ := exists_descent_pts 𝒥 β b b'
  subst hβ
  have hβ2' : β₁ (algebraMap (Localization.Away f') P.cov.B s2) ≠ 0 := fun h0 => hβ2 (by simp [h0])
  have hbb' := (cls_map c' π 𝒥 P.PB β₁ ρ b₁ b hb₁).symm.trans
    (hbb.trans (cls_map c' π 𝒥 P.PB β₁ ρ b₁' b' hb₁'))
  have := H2 β₁ hβ2' hE (injective_pullbackPicardHom_baseFibreMap c' π ρ _ hbb')
  exact hb₁.symm.trans ((congrArg (PtsAt.map 𝒥 ρ _) this).trans hb₁')

/-- (G2) **The morphism-level classifying map.**  For `M = M̄` and `β(s) ≠ 0` the Poincaré bundle
`PB` pulled back to `T_β × 𝒥_β` classifies a homomorphism `φ : 𝒥_β → J_β = Pic⁰_{T_β/M}`.
Proof sketch: (i) `T_β` is smooth projective geometrically connected (base change of the smooth
proper family, `s` chosen so that the fibres are such), so `exists_curveAJ` gives `J_β = Pic⁰`,
representing the (rigidified at `σ∘β`) Picard functor (`Pless`, `picardFunctor` representable);
(ii) the rigidification of `PB|_{T_β × 𝒥_β}` along `σ∘β` is a point of `Pic_{T_β/M}(𝒥_β)`, giving a
morphism `φ₀ : 𝒥_β → Pic_{T_β/M}`; (iii) `φ₀` lands in the degree-`0` component on every point
(degree `0` by G1, and `𝒥_β` connected), and is a homomorphism by additivity (G1) on all
`M`-points + reducedness of `𝒥_β` (a morphism of group schemes from a reduced scheme, agreeing on
`M`-points); (iv) compatibility with `aj` on `M`-points is the definition of `aj` via the functor of
points.  Size 1.5–3k lines (functor-of-points translation between the big fppf site of `Pless` and
`cls`; this is the hard leaf). -/
theorem exists_classifyingData (h : Setting k U T j π) (P : PoincareData c' π 𝒥) :
    ∃ s : Localization.Away f', s ≠ 0 ∧
      ∀ {M : Type u} [Field M] [IsAlgClosed M] (β : P.cov.B →+* M),
        β (algebraMap (Localization.Away f') P.cov.B s) ≠ 0 →
        Nonempty (ClassifyingData c' π 𝒥
          (β.comp (algebraMap (Localization.Away f') P.cov.B)) (cls c' π 𝒥 P.PB β)) := by
  obtain ⟨s1, hs1, H1⟩ := poincare_geom_basic h P
  exact exists_classifyingData_of_leaves h P s1 hs1 (fun {M} _ _ β hβ => H1 β hβ)

/-- (G3) **Dimension of the fibre Jacobian equals the dimension of `𝒥_β`** (the genus).
Proof sketch: `dim 𝒥' = ` relative dimension of the abelian scheme `𝒥` over the (connected) base
`Spec A'`, which equals the dimension of the generic fibre `𝒥_K`, and `𝒥_K ≅ J_K = Pic⁰_{T_K/K}`
by the generic Poincaré data (`P.generic`, `GoodAt`) — so `dim 𝒥' = dim J_K = g_K`.  On the other
side `dim J_β = h¹(T_β, 𝒪) = 1 - χ(𝒪_{T_β})` (tangent space of `Pic` at 0 is `H¹(𝒪)`, smoothness of
`Pic⁰` for curves), and `χ(𝒪)` is constant in the flat proper family (`fibreχ_invertible`,
`FibreDegree.lean`), so `dim J_β = g_K`.  Alternative avoiding the tangent space: `|J[ℓ]| =
ℓ^{2 dim J}` on both sides via the point groups and `aj` bijective.  Size 0.5–1k lines. -/
theorem classifyingData_dim_eq (h : Setting k U T j π) (P : PoincareData c' π 𝒥) :
    ∃ s : Localization.Away f', s ≠ 0 ∧
      ∀ {M : Type u} [Field M] [IsAlgClosed M] (β : P.cov.B →+* M),
        β (algebraMap (Localization.Away f') P.cov.B s) ≠ 0 →
        ∀ D : ClassifyingData c' π 𝒥
          (β.comp (algebraMap (Localization.Away f') P.cov.B)) (cls c' π 𝒥 P.PB β),
          Stacks.Groupoids.abelianVarietyDimension D.𝒥' =
            Stacks.Groupoids.abelianVarietyDimension D.J := by
  obtain ⟨s, hs, H⟩ := dim_eq_of_leaves h P
  exact ⟨s, hs, fun {M} _ _ β hβ D => H β hβ D.𝒥' D.J D.e D.aj D.aj_bijective⟩

/-- **Assembly**: `poincare_geom_iso` from G1–G4. -/
theorem poincare_geom_iso_of_leaves (h : Setting k U T j π) (P : PoincareData c' π 𝒥) :
    ∃ s : Localization.Away f', s ≠ 0 ∧
      ∀ {M : Type u} [Field M] [IsAlgClosed M] (β : P.cov.B →+* M),
        β (algebraMap (Localization.Away f') P.cov.B s) ≠ 0 →
        (∀ b, cls c' π 𝒥 P.PB β b ∈
          picDegZero (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)))) ∧
        (∀ b b', cls c' π 𝒥 P.PB β (b * b') = cls c' π 𝒥 P.PB β b + cls c' π 𝒥 P.PB β b') ∧
        Function.Injective (cls c' π 𝒥 P.PB β) ∧
        ∀ x ∈ picDegZero (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B))),
          ∃ b, cls c' π 𝒥 P.PB β b = x := by
  obtain ⟨s1, hs1, H1⟩ := poincare_geom_basic h P
  obtain ⟨s2, hs2, H2⟩ := exists_classifyingData h P
  obtain ⟨s3, hs3, H3⟩ := classifyingData_dim_eq h P
  refine ⟨s1 * s2 * s3, mul_ne_zero (mul_ne_zero hs1 hs2) hs3, fun {M} _ _ β hβ => ?_⟩
  simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hβ
  obtain ⟨⟨h1, h2⟩, h3⟩ := hβ
  obtain ⟨hdeg, hadd, hinj⟩ := H1 β h1
  obtain ⟨D⟩ := H2 β h2
  have hdim := H3 β h3 D
  refine ⟨hdeg, hadd, hinj, fun x hx => ?_⟩
  have hφ : ∀ b, b ≫ D.φ = D.aj (Multiplicative.ofAdd
      ⟨cls c' π 𝒥 P.PB β (D.e b), hdeg _⟩) := fun b => D.φ_spec b (hdeg _)
  have hinjφ : Function.Injective fun a : PtsAt D.𝒥' (RingHom.id M) => a ≫ D.φ := by
    intro a a' h
    simp only [hφ] at h
    have := D.aj_bijective.1 h
    have := hinj (congrArg Subtype.val (Multiplicative.ofAdd.injective this))
    exact D.e.injective this
  have hsurj := surjective_pts_of_injective D.φ hinjφ hdim
  obtain ⟨b', hb'⟩ := hsurj (D.aj (Multiplicative.ofAdd ⟨x, hx⟩))
  refine ⟨D.e b', ?_⟩
  simp only [hφ] at hb'
  have := D.aj_bijective.1 hb'
  exact congrArg Subtype.val (Multiplicative.ofAdd.injective this)

end KLOS.Neron.Spec.R2

end
