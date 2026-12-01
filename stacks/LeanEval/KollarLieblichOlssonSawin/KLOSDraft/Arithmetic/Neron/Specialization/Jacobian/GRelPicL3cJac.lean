module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3a
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3b
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicardFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicDimConst
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cPts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.CurveAJPointed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3cCurve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3cGenus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3cGeneric
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.JacobianDimension
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.TorsionDegree

set_option maxSynthPendingDepth 3

/-!
# Dimension of fibre Jacobians (G3)

Route: dimension of an abelian variety over an algebraically closed field is determined by its
group of points (`A(M)[ℓ] ≅ (ℤ/ℓ)^{2 dim A}`, Stacks 03RP(7)).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2

theorem ofSection_id_bijective {M : Type u} [Field M] (A : Over (Spec (CommRingCat.of M)))
    [GrpObj A] : Function.Bijective (PtsAt.ofSection A (RingHom.id M)) := by
  have : IsIso (CartesianMonoidalCategory.toUnit
      (Over.mk (Spec.map (CommRingCat.ofHom (RingHom.id M))) : Over (Spec (CommRingCat.of M)))) := by
    have : IsIso (CartesianMonoidalCategory.toUnit
        (Over.mk (Spec.map (CommRingCat.ofHom (RingHom.id M))) :
          Over (Spec (CommRingCat.of M)))).left := by
      show IsIso (Spec.map (CommRingCat.ofHom (RingHom.id M)))
      exact inferInstanceAs (IsIso (Spec.map (𝟙 _)))
    haveI : IsIso ((Over.forget _).map (CartesianMonoidalCategory.toUnit
      (Over.mk (Spec.map (CommRingCat.ofHom (RingHom.id M))) :
          Over (Spec (CommRingCat.of M))))) := this
    exact isIso_of_reflects_iso _ (Over.forget _)
  constructor
  · intro a b h
    exact (cancel_epi _).1 h
  · intro b
    exact ⟨inv (CartesianMonoidalCategory.toUnit _) ≫ b, by simp [PtsAt.ofSection]⟩

/-- Two abelian varieties over an algebraically closed field with isomorphic groups of points
have the same dimension. -/
theorem abelianVarietyDimension_eq_of_ptsEquiv {M : Type u} [Field M] [IsAlgClosed M]
    {A B : Over (Spec (CommRingCat.of M))} [GrpObj A] [GrpObj B]
    [IsAbelianVariety M A] [IsAbelianVariety M B]
    (e : PtsAt A (RingHom.id M) ≃* PtsAt B (RingHom.id M)) :
    Stacks.Groupoids.abelianVarietyDimension A = Stacks.Groupoids.abelianVarietyDimension B := by
  obtain ⟨ℓ, hℓ, hℓp⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ IsUnit (ℓ : M) := by
    obtain ⟨p, hp⟩ := CharP.exists M
    by_cases h0 : p = 0
    · subst h0
      refine ⟨2, Nat.prime_two, ?_⟩
      haveI := hp
      have : CharZero M := CharP.charP_to_charZero M
      exact (Nat.cast_ne_zero.2 two_ne_zero : ((2 : ℕ) : M) ≠ 0).isUnit
    · obtain ⟨ℓ, hle, hℓ⟩ := Nat.exists_infinite_primes (p + 1)
      refine ⟨ℓ, hℓ, ?_⟩
      rw [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff M p]
      intro hd
      have hpp := (CharP.char_is_prime_or_zero M p).resolve_right h0
      rcases hℓ.eq_one_or_self_of_dvd p hd with h1 | h1
      · exact hpp.one_lt.ne' h1
      · omega
  obtain ⟨e1⟩ := Stacks.Groupoids.nonempty_torsionBy_addEquiv_of_isUnit M A ℓ hℓp
  obtain ⟨e2⟩ := Stacks.Groupoids.nonempty_torsionBy_addEquiv_of_isUnit M B ℓ hℓp
  let eA : Additive (𝟙_ (Over (Spec (CommRingCat.of M))) ⟶ A) ≃+ Additive (PtsAt A (RingHom.id M)) :=
    (MulEquiv.ofBijective (PtsAt.ofSection A (RingHom.id M)) (ofSection_id_bijective A)).toAdditive
  let eB : Additive (𝟙_ (Over (Spec (CommRingCat.of M))) ⟶ B) ≃+ Additive (PtsAt B (RingHom.id M)) :=
    (MulEquiv.ofBijective (PtsAt.ofSection B (RingHom.id M)) (ofSection_id_bijective B)).toAdditive
  let f : Additive (𝟙_ (Over (Spec (CommRingCat.of M))) ⟶ A) ≃+
      Additive (𝟙_ (Over (Spec (CommRingCat.of M))) ⟶ B) :=
    (eA.trans e.toAdditive).trans eB.symm
  have hT : AddSubgroup.torsionBy (Additive (𝟙_ (Over (Spec (CommRingCat.of M))) ⟶ A)) ℓ ≃+
      AddSubgroup.torsionBy (Additive (𝟙_ (Over (Spec (CommRingCat.of M))) ⟶ B)) ℓ :=
    { Equiv.subtypeEquiv f.toEquiv (fun x => by
        change ((ℓ : ℤ) • x = 0) ↔ ((ℓ : ℤ) • f x = 0)
        rw [← map_zsmul]
        exact ⟨fun h => by rw [h, map_zero], fun h => f.injective (by rw [h, map_zero])⟩) with
      map_add' := fun x y => Subtype.ext (map_add f x.1 y.1) }
  have hc := Nat.card_congr ((e1.symm.trans hT).trans e2).toEquiv
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  simp [Nat.card_eq_fintype_card, ZMod.card] at hc
  have := Nat.pow_right_injective hℓ.two_le hc
  omega
/-! ### Fibres of the abelian scheme and of the curve -/

section Leaves

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- The fibre `𝒥_ψ = 𝒥 ×_{Spec A} Spec M` of a group scheme over `Spec A` at a ring map
`ψ : A → M`, as a group scheme over `Spec M`. -/
abbrev fibreAV {A : Type u} [CommRing A] (𝒥 : Over (Spec (CommRingCat.of A))) [GrpObj 𝒥]
    {M : Type u} [Field M] (ψ : A →+* M) : Over (Spec (CommRingCat.of M)) :=
  @KLOS.MordellWeil.Weak.Spreading.restrictGrpObj A _ M _ ψ.toAlgebra 𝒥 _

instance fibreAV.grp {A : Type u} [CommRing A] (𝒥 : Over (Spec (CommRingCat.of A))) [GrpObj 𝒥]
    {M : Type u} [Field M] (ψ : A →+* M) : GrpObj (fibreAV 𝒥 ψ) :=
  @KLOS.MordellWeil.Weak.Spreading.restrictGrp A _ M _ ψ.toAlgebra 𝒥 _

instance fibreAV.abelianVariety {A : Type u} [CommRing A]
    (𝒥 : Over (Spec (CommRingCat.of A))) [GrpObj 𝒥] [IsAbelianScheme 𝒥]
    {M : Type u} [Field M] (ψ : A →+* M) : IsAbelianVariety M (fibreAV 𝒥 ψ) :=
  @KLOS.Neron.Spec.isAbelianVariety_restrict A M _ _ ψ.toAlgebra 𝒥 _ _

/-- **(a) Constancy of the fibre dimension of an abelian scheme over a domain** (connected base):
`dim 𝒥_ψ₁ = dim 𝒥_ψ₂` for any two field-valued points of `Spec A`.  Proved in `RelPicDimConst`:
`dim 𝒥_ψ` is the fibre dimension of `𝒥 → Spec A` at the image point (field-extension invariance,
`KLOS.AV.abelianVarietyDimension_pullback`), which is locally constant (Stacks 0D4J,
`isLocallyConstant_fiberDimension`: proper, flat, finitely presented) on the irreducible `Spec A`. -/
theorem fibreAV_dim_const {A : Type u} [CommRing A] [IsDomain A]
    (𝒥 : Over (Spec (CommRingCat.of A))) [GrpObj 𝒥] [IsAbelianScheme 𝒥]
    {M₁ M₂ : Type u} [Field M₁] [Field M₂] (ψ₁ : A →+* M₁) (ψ₂ : A →+* M₂) :
    Stacks.Groupoids.abelianVarietyDimension (fibreAV 𝒥 ψ₁) =
      Stacks.Groupoids.abelianVarietyDimension (fibreAV 𝒥 ψ₂) :=
  KLOS.Neron.Spec.R2.dim_restrict_const 𝒥 ψ₁ ψ₂

variable {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab']

/-- **(d) The fibres of `π` over field points are smooth proper curves.**  From `Setting`: `π` is
smooth of relative dimension one, projective, with geometrically connected fibres; all are stable
under the base change `T_ψ = T ×_U Spec M → Spec M`. -/
theorem baseFibre_curve (h : GSetting k Cb U T cb j π) (c' : Chart (j ≫ cb) Ab')
    {M : Type u} [Field M] (ψ : Ab' →+* M) :
    IsCurve M (baseFibreπ c' π ψ) ∧ Smooth (baseFibreπ c' π ψ) ∧ IsProper (baseFibreπ c' π ψ) :=
  KLOS.Neron.Spec.G.R2.Curve.baseFibre_curve_aux h c' ψ

/-- **(b) The genus of the fibres of `π` is constant** over the (connected) base `Spec A'`.
Proof outline: `T_ψ → Spec M` is the base change of the flat (smooth) proper `T ×_U Spec A' → Spec A'`,
so `s ↦ χ(𝒪_{T_s})` is locally constant (`fibreχ_invertible` applied to `𝒪`) hence constant on the
connected `Spec A'`, and commutes with base change; for a smooth proper geometrically connected
curve `h⁰(𝒪) = 1`, `h² = 0`, so `genus = 1 - χ(𝒪)`. -/
theorem genus_baseFibre_const (h : GSetting k Cb U T cb j π) (c' : Chart (j ≫ cb) Ab')
    {M₁ M₂ : Type u} [Field M₁] [Field M₂] (ψ₁ : Ab' →+* M₁)
    (ψ₂ : Ab' →+* M₂) :
    genus (baseFibreπ c' π ψ₁) = genus (baseFibreπ c' π ψ₂) :=
  genus_baseFibre_const_of_dim c' h ψ₁ ψ₂
    (((baseFibre_curve h c' ψ₁).1).topologicalKrullDim_eq_one.le)
    (((baseFibre_curve h c' ψ₂).1).topologicalKrullDim_eq_one.le)

/-- **(c) Generic comparison `dim 𝒥_η = genus T_η`.**  For Poincaré data `P` there is a generic field
point `ψ₀ : A' → L` (injective; `L` the residue field of a minimal prime of `B` — `B` is flat over
the domain `A'` so minimal primes contract to `(0)`; `EssFT` since `B` is finite over `A'_a`) at
which `PoincareData.generic` gives `GoodAt` and hence `𝒥(L') ≅ Pic⁰(T_{L'})` for all finite `L'/L`.
Since the `ℓ`-torsion of the abelian variety `𝒥_{L̄}` is defined over a finite extension, the torsion
count (as in `abelianVarietyDimension_eq_of_ptsEquiv`, against the Jacobian of `T_L̄`, whose
dimension is `genus` by `Stacks.Zeta.exists_jacobian_data_abelianVarietyDimension_eq_genus`) and
invariance of dimension and genus under field extension give `dim 𝒥_ψ₀ = genus T_ψ₀`. -/
theorem generic_dim_eq_genus (h : GSetting k Cb U T cb j π) {c' : Chart (j ≫ cb) Ab'}
    {𝒥 : Over (Spec (CommRingCat.of (Ab')))} [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (P : PoincareData c' π 𝒥) :
    ∃ (L : Type u) (_ : Field L) (ψ₀ : Ab' →+* L), Function.Injective ψ₀ ∧
      Stacks.Groupoids.abelianVarietyDimension (fibreAV 𝒥 ψ₀) =
        genus (baseFibreπ c' π ψ₀) := by
  obtain ⟨L, _, ψ₀, hinj, G, hGd, hG⟩ := generic_pts_equiv h P
  refine ⟨L, inferInstance, ψ₀, hinj, ?_⟩
  rw [← hGd]
  refine KLOS.Neron.Spec.R2.abelianVarietyDimension_eq_of_finite_ptsEquiv (L := L) (X := fibreAV 𝒥 ψ₀) (Y := G.J)
    (fun F _ φ hφ => ?_)
  let e := (hG F φ hφ).some
  letI : Algebra (Ab') L := ψ₀.toAlgebra
  exact (KLOS.MordellWeil.Weak.Spreading.restrictPts' 𝒥 φ (φ.comp ψ₀) rfl).trans e

end Leaves

/-! ### Dimension comparison (G3) from the leaves -/

section DimEq

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
    {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] {c' : Chart (j ≫ cb) Ab'}
    {𝒥 : Over (Spec (CommRingCat.of (Ab')))} [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥]

/-- **G3 in unbundled form.**  If `𝒥'` is an abelian variety over an algebraically closed `M` whose
`M`-points are those of `𝒥` at `ψ = β ∘ ι`, and `J` is an abelian variety whose `M`-points are
`Pic⁰(T_ψ)`, then `dim 𝒥' = dim J`.  (`ClassifyingData` supplies `e` and `aj`.) -/
theorem dim_eq_of_leaves (h : GSetting k Cb U T cb j π) (P : PoincareData c' π 𝒥) :
    ∃ s : Ab', s ≠ 0 ∧
      ∀ {M : Type u} [Field M] [IsAlgClosed M] (β : P.cov.B →+* M),
        β (algebraMap (Ab') P.cov.B s) ≠ 0 →
        ∀ (𝒥' J : Over (Spec (CommRingCat.of M))) [GrpObj 𝒥'] [IsAbelianVariety M 𝒥']
          [GrpObj J] [IsAbelianVariety M J]
          (e : PtsAt 𝒥' (RingHom.id M) ≃*
            PtsAt 𝒥 (β.comp (algebraMap (Ab') P.cov.B)))
          (aj : Multiplicative (picDegZero (baseFibreπ c' π
            (β.comp (algebraMap (Ab') P.cov.B)))) →* PtsAt J (RingHom.id M)),
          Function.Bijective aj →
          Stacks.Groupoids.abelianVarietyDimension 𝒥' =
            Stacks.Groupoids.abelianVarietyDimension J := by
  refine ⟨1, one_ne_zero, fun {M} _ _ β _ 𝒥' J _ _ _ _ e aj haj => ?_⟩
  let ψ := β.comp (algebraMap (Ab') P.cov.B)
  -- the fibre `𝒥_ψ`
  have hA : Stacks.Groupoids.abelianVarietyDimension 𝒥' =
      Stacks.Groupoids.abelianVarietyDimension (fibreAV 𝒥 ψ) := by
    letI : Algebra (Ab') M := ψ.toAlgebra
    exact abelianVarietyDimension_eq_of_ptsEquiv (M := M)
      (e.trans (KLOS.MordellWeil.Weak.Spreading.restrictPts' 𝒥 (RingHom.id M) ψ rfl).symm)
  -- the Jacobian of `T_ψ`
  obtain ⟨hc, hs, hp⟩ := baseFibre_curve h c' ψ
  have hdim : topologicalKrullDim (baseFibre c' π ψ) ≤ 1 := hc.topologicalKrullDim_eq_one.le
  obtain ⟨A, _, _, eA, hAd⟩ :=
    Stacks.Zeta.exists_jacobian_data_abelianVarietyDimension_eq_genus (baseFibreπ c' π ψ) hdim
  have eJ : PtsAt J (RingHom.id M) ≃* PtsAt A (RingHom.id M) :=
    ((MulEquiv.ofBijective aj haj).symm.trans
      ((KLOS.Neron.Spec.Pointed.picDegZeroEquiv (baseFibreπ c' π ψ) hdim).toMultiplicative.trans
        eA.toMultiplicative.symm)).trans
      (MulEquiv.ofBijective (PtsAt.ofSection A (RingHom.id M)) (ofSection_id_bijective A))
  have hB : Stacks.Groupoids.abelianVarietyDimension J = genus (baseFibreπ c' π ψ) :=
    (abelianVarietyDimension_eq_of_ptsEquiv eJ).trans hAd
  -- constancy of dimension and genus
  obtain ⟨L, _, ψ₀, -, hL⟩ := generic_dim_eq_genus h P
  have hC : Stacks.Groupoids.abelianVarietyDimension (fibreAV 𝒥 ψ) =
      genus (baseFibreπ c' π ψ) :=
    (fibreAV_dim_const 𝒥 ψ ψ₀).trans (hL.trans (genus_baseFibre_const h c' ψ₀ ψ))
  rw [hA, hB, hC]

end DimEq

end KLOS.Neron.Spec.G.R2

end
