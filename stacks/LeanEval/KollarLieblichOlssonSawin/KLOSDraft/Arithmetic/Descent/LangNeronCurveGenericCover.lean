module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveCover
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveTransport
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveFieldCover
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123E0
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.KrullDimAway
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.GSettingAffine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.JacobianSurjection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L2Pt

set_option maxSynthPendingDepth 3

/-!
# Sub-lemma F-a: a generic cover of `J` by the Jacobian of a spread-out curve family

See the docstring of `exists_genericCover`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  TensorProduct KLOS.Neron KLOS.Neron.Spec KLOS.Neron.Spec.G

open KLOS.Descent.Lnt (GSetting)
open KLOS.Descent.Transport
open KLOS.MordellWeil.Weak.Spreading (restrictPts specAlg restrictGrpObj)
open KLOS.Neron.Spec.G (IsGBase Chart baseFibreπ)

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
  {J : Over (Spec (CommRingCat.of A))} [GrpObj J]

/-- **F-a(iii) (transport of the cover along the generic fibre of a spread-out family).**
Let `π : T ⟶ U = Spec A_g` be a smooth projective family of curves with geometrically connected
fibres, `c` the chart `ι = 𝟙` and `L` a field with an `A_g`-algebra structure, isomorphic over `A_g`
to `K` (`θ`).  If `C/K` is the generic fibre of `π` (`e`, with the section `σ` coming from a section
of `π`), then the cover data `(G₀, φ₀, m, hqs)` of `C` over `K` (F-a(i)) gives the cover data of
the fibre `baseFibreπ c π (algebraMap A_g L)` over `L`: a `CurveAJ` `G` of that fibre and
`φK` into `J_L`, quasi-surjective on `L`-points.

Proof: base change along the field isomorphism `θ` (`baseChangeAJ`, RelPicR2_L2BC.lean:89; homs via
`baseChangeOver`), then `exists_curveAJ_univ_of_point` (RelPicR2_L2Pt.lean:171) for the fibre with
its section and `exists_iso_of_pointed` (RelPicR2_L2BC.lean:228) to identify the two Abel–Jacobi
data, transporting `φ₀` and `hqs`. -/
theorem exists_cover_of_spread (g : A) [IsGBase k (Localization.Away g)]
    {p : Spec (CommRingCat.of (Localization.Away g)) ⟶ Spec (CommRingCat.of k)}
    (c : Chart p (Localization.Away g)) (hc : c.ι = 𝟙 _)
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (K L : Type u) [Field K] [Field L] [Algebra A K] [Algebra A L]
    [Algebra (Localization.Away g) K] [Algebra (Localization.Away g) L]
    [IsScalarTower A (Localization.Away g) K] [IsScalarTower A (Localization.Away g) L]
    (θ : K ≃ₐ[Localization.Away g] L)
    (C : Scheme.{u}) (f : C ⟶ Spec (CommRingCat.of K)) (G₀ : CurveAJ f)
    (φ₀ : G₀.J ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A K)))).obj J)
    [IsMonHom φ₀] (m : ℕ) (hm : 0 < m)
    (hqs : ∀ y : PtsAt ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A K)))).obj J) (RingHom.id K),
      ∃ x : PtsAt G₀.J (RingHom.id K), x ≫ φ₀ = y ^ m)
    (σ : Spec (CommRingCat.of K) ⟶ C) (hσ : σ ≫ f = 𝟙 _)
    {T : Scheme.{u}} (π : T ⟶ Spec (CommRingCat.of (Localization.Away g)))
    (σ' : Spec (CommRingCat.of (Localization.Away g)) ⟶ T) (hσ' : σ' ≫ π = 𝟙 _)
    (e : pullback π (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away g) K))) ≅ C)
    (hsm : SmoothOfRelativeDimension 1 π) (hproj : IsProjectiveMorphism π)
    (hconn : GeomConnectedFibres π)
    (he : e.hom ≫ f = pullback.snd _ _)
    (hσe : pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away g) K)) ≫ σ')
      (𝟙 _) (by simp [hσ']) ≫ e.hom = σ) :
    ∃ (G : CurveAJ (baseFibreπ c π (algebraMap (Localization.Away g) L)))
      (φK : G.J ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A L)))).obj J)
      (_ : IsMonHom φK) (m : ℕ), 0 < m ∧
        ∀ y : PtsAt ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A L)))).obj J) (RingHom.id L),
          ∃ x : PtsAt G.J (RingHom.id L), x ≫ φK = y ^ m := by
  classical
  -- the field map `K → L` and the algebra structure it defines
  letI : Algebra K L := (θ : K →+* L).toAlgebra
  have hKL : algebraMap K L = (θ : K →+* L) := rfl
  have hκ : (algebraMap K L).comp (algebraMap (Localization.Away g) K) =
      algebraMap (Localization.Away g) L := by
    rw [hKL]; ext x; exact θ.commutes x
  have hAL : (algebraMap K L).comp (algebraMap A K) = algebraMap A L := by
    rw [IsScalarTower.algebraMap_eq A (Localization.Away g) K,
      IsScalarTower.algebraMap_eq A (Localization.Away g) L, ← RingHom.comp_assoc, hκ]
  have hK : EssFT (algebraMap K L) := essFT_of_surjective _ θ.surjective
  let G1 := KLOS.Neron.Spec.R2.L2.Gen.baseChangeAJ G₀ hK
  let κ := algebraMap (Localization.Away g) K
  let e' : baseFibre c π κ ≅ C :=
    pullback.congrHom rfl (by rw [hc, Category.comp_id]) ≪≫ e
  have he' : e'.hom ≫ f = baseFibreπ c π κ := by
    have : e'.hom = (pullback.congrHom rfl (by rw [hc, Category.comp_id])).hom ≫ e.hom := rfl
    rw [this]
    erw [Category.assoc, he]
    unfold KLOS.Neron.Spec.G.baseFibreπ
    erw [pullback.congrHom_hom, pullback.lift_snd]
    exact Category.comp_id _
  let e₂ : extCurve f (algebraMap K L) ≅ baseFibre c π ((algebraMap K L).comp κ) :=
    (extIso e' he' (algebraMap K L)).symm ≪≫ fibreExtIso c π κ (algebraMap K L)
  have he₂ : e₂.hom ≫ baseFibreπ c π ((algebraMap K L).comp κ) =
      extCurveπ f (algebraMap K L) := by
    have h1 := KLOS.Neron.Spec.G.fibreExtIso_hom_comp c π κ (algebraMap K L)
    have h2 := extIso_inv_snd e' he' (algebraMap K L)
    change ((extIso e' he' (algebraMap K L)).inv ≫ (KLOS.Neron.Spec.G.fibreExtIso c π κ
      (algebraMap K L)).hom) ≫ pullback.snd π (Spec.map (CommRingCat.ofHom
        ((algebraMap K L).comp κ)) ≫ c.ι) = _
    erw [Category.assoc, h1]
    exact h2
  let G2 := CurveAJ.transport e₂ he₂ G1
  rw [← hκ]
  have hv : specAlg K L ≫ Spec.map (CommRingCat.ofHom (algebraMap A K)) =
      Spec.map (CommRingCat.ofHom (algebraMap A L)) := by
    rw [specAlg, ← Spec.map_comp, ← hAL]; rfl
  obtain ⟨i, hi1, hi2⟩ := exists_pbComp_iso J (specAlg K L)
    (Spec.map (CommRingCat.ofHom (algebraMap A K))) _ hv
  let φ₀' : G2.J ⟶ (Over.pullback (specAlg K L)).obj
      ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A K)))).obj J) :=
    (Over.pullback (specAlg K L)).map φ₀
  haveI h0 : IsMonHom φ₀' := KLOS.AV.isMonHom_pullback_map _ φ₀
  refine ⟨G2, φ₀' ≫ i.hom, ?_, m, hm, ?_⟩
  · exact @instIsMonHomComp _ _ _ _ _ _ _ _ _ φ₀' i.hom h0 hi1
  intro y
  let 𝒢 := (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A K)))).obj J
  have hρ : (θ.symm : L →+* K).comp ((RingHom.id L).comp (algebraMap K L)) = RingHom.id K := by
    ext x; exact θ.symm_apply_apply x
  have hρ' : (algebraMap K L).comp (θ.symm : L →+* K) = RingHom.id L := by
    ext x; exact θ.apply_symm_apply x
  have hh : (algebraMap K L).comp (RingHom.id K) = (RingHom.id L).comp (algebraMap K L) := rfl
  let y1 : PtsAt (restrictGrpObj L 𝒢) (RingHom.id L) := y ≫ i.inv
  let z := restrictPts 𝒢 (RingHom.id L) y1
  obtain ⟨x₀, hx₀⟩ := hqs (PtsAt.map 𝒢 (θ.symm : L →+* K) hρ z)
  let x₁ := PtsAt.map G₀.J (algebraMap K L) hh x₀
  let x : PtsAt G2.J (RingHom.id L) := (restrictPts G₀.J (RingHom.id L)).symm x₁
  have hφ : φ₀'.left ≫ pullback.fst 𝒢.hom (specAlg K L) =
      pullback.fst G₀.J.hom (specAlg K L) ≫ φ₀.left := by
    simp [φ₀']
    exact pullback.lift_fst _ _ _
  have key : x ≫ φ₀' = y1 ^ m := by
    apply (restrictPts 𝒢 (RingHom.id L)).injective
    refine (restrictPts_comp_map φ₀ φ₀' hφ (RingHom.id L) x).trans ?_
    rw [MulEquiv.apply_symm_apply, map_pow]
    have h1 : x₁ ≫ φ₀ = PtsAt.map 𝒢 (algebraMap K L) hh (x₀ ≫ φ₀) := by
      show (ptsHom (algebraMap K L) hh ≫ x₀) ≫ φ₀ = ptsHom (algebraMap K L) hh ≫ (x₀ ≫ φ₀)
      exact Category.assoc _ _ _
    rw [h1, hx₀, map_pow, PtsAt.map_map, ptsMap_of_eq_id _ hρ']
  refine ⟨x, ?_⟩
  rw [← Category.assoc, key]
  haveI := hi2
  have hp : y1 ^ m = (y ^ m) ≫ i.inv :=
    (@MonObj.pow_comp _ _ _ _ _ _ _ _ y m i.inv hi2).symm
  rw [hp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

section Aux

/-- `Algebra (A_g) K` for a fraction field `K` of `A` (`g ≠ 0`). -/
@[instance_reducible] def awayAlgebraFraction (g : A) (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
    [IsDomain A] (hg : g ≠ 0) : Algebra (Localization.Away g) K :=
  (IsLocalization.Away.lift (S := Localization.Away g) g
    (show IsUnit (algebraMap A K g) from
      IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hg))).toAlgebra

theorem awayAlgebraFraction_tower (g : A) (K : Type u) [Field K] [Algebra A K]
    [IsFractionRing A K] [IsDomain A] (hg : g ≠ 0) :
    @IsScalarTower A (Localization.Away g) K _ (awayAlgebraFraction g K hg).toSMul _ := by
  letI := awayAlgebraFraction g K hg
  refine IsScalarTower.of_algebraMap_eq fun x => ?_
  show _ = IsLocalization.Away.lift g _ (algebraMap A (Localization.Away g) x)
  simp

theorem awayAlgebraFraction_isFractionRing (g : A) (K : Type u) [Field K] [Algebra A K]
    [IsFractionRing A K] [IsDomain A] (hg : g ≠ 0) :
    @IsFractionRing (Localization.Away g) _ K _ (awayAlgebraFraction g K hg) := by
  letI := awayAlgebraFraction g K hg
  haveI := awayAlgebraFraction_tower g K hg
  exact IsFractionRing.isFractionRing_of_isLocalization (Submonoid.powers g) _ _
    (powers_le_nonZeroDivisors_of_noZeroDivisors hg)

end Aux

/-- **F-a (Jacobian cover of `J_K`, spread out to a curve family over `U = Spec A_g`).**
Let `k = k̄` (char. `0`), `A` a smooth `k`-domain of dimension `≤ 1`, `J/Spec A` an abelian scheme.
There are `g ≠ 0`, a `GSetting` (smooth projective curve family `π : T ⟶ U`, `U` a smooth affine curve
over `k` with smooth projective compactification `j : U ⟶ Cb`, geometrically connected fibres, a section
`σ`), the chart `Spec A_g ↪ U`, the Abel–Jacobi data `G` (Jacobian `G.J`) of the generic fibre
`T_K` (`K = Frac A_g`) and a homomorphism `φK : G.J ⟶ J_K` quasi-surjective on `K`-points.

Proof (≈ 5–8 h; split further if needed):
1. `K := FractionRing A`; `J_K` is an abelian variety over the infinite char-0 field `K`.
   `KLOS.MordellWeil.exists_jacobian_surjection` (JacobianSurjection.lean:127) gives a pointed smooth
   projective curve `(Γ, σ_Γ)/K` and a surjective hom `Jac(Γ) → J_K`;
   `KLOS.AV.exists_quasi_section_points` (AbelianVariety/PoincareSectionPoints.lean:33) gives the
   points-level quasi-section.
2. Spread `Γ` out: `E123.exists_spread_curve` (E123E0.lean:30, sorried — separate task) with
   `Ab0 = A`, giving `s ≠ 0` and `π : T ⟶ Spec A_s`, `σ'`, `T_K ≅ Γ`.  Take `U = Spec A_g`, `g = s`.
3. `GSetting.exists_of_affineCurve` (Lnt/GSettingAffine.lean:27; needs `IsCurve`, `IsAffine`,
   `IsRegular U` from `A` smooth) gives `Cb, cb, j`; the chart is `c.ι = 𝟙` (`IsGBase` from
   `Algebra.isRegularRing_of_smooth`).
4. `G`: `exists_curveAJ_univ_of_point` (RelPicR2_L2Pt.lean:171) for `baseFibreπ c π κ`;
   transport `φ_Γ` and the quasi-section along `T_K ≅ Γ` and along the uniqueness of pointed Abel–Jacobi data
   (`exists_iso_of_pointed`, RelPicR2_L2BC.lean:228). -/
theorem exists_genericCover [IsAlgClosed k] [CharZero k] [IsDomain A] [Algebra.Smooth k A]
    [Ring.KrullDimLE 1 A] (hA : ¬ IsField A) (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    [IsCommMonObj J] [IsAbelianScheme J] : Nonempty (GenericCover k J) := by
  classical
  haveI : CharZero A := charZero_of_injective_algebraMap (algebraMap k A).injective
  haveI : CharZero (FractionRing A) := inferInstance
  obtain ⟨C, f, h1, h2, h3, h4, h5, σ, hσ, G₀, φ₀, hφ₀, m, hm, hqs⟩ :=
    exists_fieldCover (A := A) J (FractionRing A)
  haveI := h1; haveI := h2; haveI := h3; haveI := h4; haveI := h5
  obtain ⟨s, hs, hsp⟩ := E123.exists_spread_curve k (FractionRing A) A C f σ hσ
  letI := awayAlgebraFraction s (FractionRing A) hs
  haveI := awayAlgebraFraction_tower s (FractionRing A) hs
  haveI := awayAlgebraFraction_isFractionRing s (FractionRing A) hs
  obtain ⟨T, π, σ', hσ', e, hsm, hproj, hconn, he, hσe⟩ := hsp (Localization.Away s)
  haveI : Algebra.Smooth k (Localization.Away s) := Algebra.Smooth.localization_away s
  haveI : IsDomain (Localization.Away s) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  haveI : IsGBase k (Localization.Away s) :=
    ⟨inferInstance, Algebra.isRegularRing_of_smooth k _, inferInstance⟩
  let cU : Spec (CommRingCat.of (Localization.Away s)) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away s)))
  haveI : IsCurve k cU :=
    { toIsVariety := KLOS.AV.isVariety_spec _
      topologicalKrullDim_eq_one := by
        rw [KLOS.AV.topologicalKrullDim_spec, ringKrullDim_away_eq_one (k := k) hA s hs] }
  have hreg : IsRegular (Spec (CommRingCat.of (Localization.Away s))) :=
    (isRegular_spec_iff _).2 inferInstance
  obtain ⟨Cb, cb, j, hj, hG⟩ := Lnt.GSetting.exists_of_affineCurve (T := T) cU hreg hsm hproj hconn
  let c : Chart (j ≫ cb) (Localization.Away s) := ⟨𝟙 _, by rw [hj]; simp [cU]⟩
  obtain ⟨G, φK, hφK, m', hm', hqs'⟩ :=
    exists_cover_of_spread s c rfl J (FractionRing A) (FractionRing (Localization.Away s))
      (IsLocalization.algEquiv (nonZeroDivisors (Localization.Away s)) _ _)
      C f G₀ φ₀ m hm hqs σ hσ π σ' hσ' e hsm hproj hconn he hσe
  exact ⟨⟨s, hs, Cb, _, T, cb, j, π, hG, c, σ', hσ', G, φK, m', hm', hqs'⟩⟩

end KLOS.Descent

end
