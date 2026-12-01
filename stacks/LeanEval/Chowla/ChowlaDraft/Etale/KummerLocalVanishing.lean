module

public import Mathlib
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.AffineLineConstantUnit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.AffineLineStalkCount
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.CurveHigherDirectImageVanishing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.AffineLineHigherDirectImage
public import LeanEval.Chowla.ChowlaDraft.Etale.SmoothBaseChangeAb
public import LeanEval.Chowla.ChowlaDraft.Etale.StalkUniqueLift

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Local cohomology of the quadratic Kummer sheaf at the branch point

Let `K` be a separably closed field, `ℓ` odd and invertible in `K`, `Λ = ℤ/ℓ`,
`j : 𝐆_m ⟶ 𝐀¹_K`.  The quadratic Kummer sheaf `L` on `𝐆_m` is the `(-1)`-eigensheaf of `π_* Λ`
for the double cover `π : 𝐆_m → 𝐆_m`, `t ↦ t²`.  Since `2` is invertible on `Λ`,
`π_* Λ ≅ Λ ⊕ L`; we use exactly this as the characterisation (`IsQuadraticKummerSheaf`).

**Main result** `ChowlaDraft.stalk_rightDerived_quadraticKummer_isZero`: all stalks of
`R^q j_* L` at geometric points over the origin vanish.

Proof strategy (cardinality count, avoiding any explicit Galois action): `R^q j_*` is additive,
so `R^q j_* (π_*Λ) ≅ R^q j_* Λ ⊕ R^q j_* L`.  Stalks of `R^q j_* Λ` at the origin are finite
(`ℓ, ℓ, 1, 1, …` elements), and the stalks of `R^q j_* π_*Λ` have the same cardinality (finite
pushforward `π̄ = (t ↦ t²)` is exact and a universal homeomorphism over the origin, and
`j ∘ π = π̄ ∘ j'`).  Hence the stalk of `R^q j_* L` has one element.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
  Stacks.EtaleCohomology Stacks.EtaleCohomology.Purity

universe u

namespace ChowlaDraft

variable (K : Type u) [Field K]

/-- The squaring map `t ↦ t²` on `𝐀¹_K`. -/
def squareMap : affineLine K ⟶ affineLine K :=
  AffineSpace.homOfVector (affineLine K ↘ Spec (.of K)) (fun _ => coordinate K ^ 2)

/-- The preimage of `𝐆_m` under squaring, `D(t²)` (equal to `𝐆_m`). -/
abbrev squarePreimage : (affineLine K).Opens := squareMap K ⁻¹ᵁ punctured K

/-- The Kummer double cover `π : D(t²) → 𝐆_m`, `t ↦ t²`. -/
def kummerDoubleCover : (squarePreimage K).toScheme ⟶ (punctured K).toScheme :=
  squareMap K ∣_ punctured K

/-- The constant sheaf `ℤ/ℓ` of `Ab` on the small étale site of `X`. -/
abbrev constZMod (X : Scheme.{u}) (ℓ : ℕ) : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
    (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))

/-- `L` is the quadratic Kummer sheaf on `𝐆_m` with coefficients `ℤ/ℓ`: the complement of the
trivial summand `Λ` in `π_* Λ` (`Λ ⊕ L ≅ π_* Λ`, the `(-1)`-eigensheaf of the deck involution). -/
def IsQuadraticKummerSheaf (ℓ : ℕ)
    (L : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}) : Prop :=
  Nonempty ((smallEtalePushforwardAb (kummerDoubleCover K)).obj (constZMod _ ℓ) ≅
    constZMod (punctured K).toScheme ℓ ⊞ L)

/-- All stalks of `R^q j_* F` at geometric points over the origin vanish. -/
def VanishesAtOrigin (F : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    Prop :=
  ∀ (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ affineLine K),
    Set.range x.base ⊆ ((punctured K : Set (affineLine K)))ᶜ →
    IsZero ((smallEtaleStalkAb x).obj
      (((smallEtalePushforwardAb (punctured K).ι).rightDerived q).obj F))

variable {K}

section Descent

open Stacks.EtaleCohomology.SeparableBaseChange

/-- The constant sheaf `ℤ/ℓ` has stalks killed by `ℓ`. -/
theorem nsmul_id_constZMod (X : Scheme.{u}) (ℓ : ℕ) : ℓ • 𝟙 (constZMod X ℓ) = 0 := by
  have h : ℓ • 𝟙 (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))) = 0 := by
    ext a
    show ℓ • a.down = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod ℓ), ZMod.natCast_self, zero_smul]
  have := congrArg (fun f => (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).map f) h
  simpa [Functor.map_nsmul] using this

/-- Along `Spec L ⟶ Spec F` with `F` separably closed, stalks of `R^q j_* G` at the image of a point
of the base change are those of `R^q` of the base change of `G`. -/
theorem nonempty_stalk_comp_snd_iso_of_isSepClosed {F : Type u} [Field F] [IsSepClosed F]
    (q : ℕ) (G : Sheaf (smallEtaleTopology (punctured F).toScheme) Ab.{u + 1})
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x' : Spec (.of Ω) ⟶ Limits.pullback (Purity.specMap F (AlgebraicClosure F))
      (affineLine F ↘ Spec (.of F))) :
    Nonempty ((smallEtaleStalkAb (x' ≫ pullback.snd (Purity.specMap F (AlgebraicClosure F))
        (affineLine F ↘ Spec (.of F)))).obj
        (((smallEtalePushforwardAb (punctured F).ι).rightDerived q).obj G) ≅
      (smallEtaleStalkAb x').obj (((smallEtalePushforwardAb
        (SeparableBaseChange.baseChangeMap (affineLine F ↘ Spec (.of F)) (punctured F).ι
          (Purity.specMap F (AlgebraicClosure F)))).rightDerived q).obj
            ((smallEtalePullbackAb (Purity.puncturedProj F (AlgebraicClosure F))).obj G))) := by
  let s := Purity.specMap F (AlgebraicClosure F)
  let πF := affineLine F ↘ Spec (.of F)
  let j := (punctured F).ι
  have := universalHomeomorphism_spec_algebraicClosure F
  let f' := pullback.snd s πF
  let e' := pullback.snd s (j ≫ πF)
  let h := SeparableBaseChange.baseChangeMap πF j s
  have sq := SeparableBaseChange.isPullback_baseChangeMap πF j s
  have : UniversalHomeomorphism f' := universalHomeomorphism_pullback_snd s πF
  have : UniversalHomeomorphism e' := universalHomeomorphism_pullback_snd s (j ≫ πF)
  have := isEquivalence_smallEtalePushforwardAb_of_universalHomeomorphism f'
  have hb := isIso_higherBaseChangeMapAb_app_of_universalHomeomorphism e' j (𝟙 _) rfl (e' ≫ j)
    (by simp) q G
  let eR : ((smallEtalePushforwardAb j).rightDerived q).obj G ≅
      (smallEtalePushforwardAb f').obj (((smallEtalePushforwardAb h).rightDerived q).obj
        ((smallEtalePullbackAb e').obj G)) :=
    ((smallEtalePullbackAbIdOf (𝟙 _) rfl).app _).symm ≪≫ @asIso _ _ _ _ _ hb ≪≫
      (Functor.rightDerivedIsoOfNatIso (eqToIso (congrArg smallEtalePushforwardAb sq.w.symm))
        q).app _ ≪≫
      (Functor.rightDerivedIsoOfNatIso (smallEtalePushforwardAbCompIso h f').symm q).app _ ≪≫
      ((smallEtalePushforwardAb h).rightDerivedCompIso (smallEtalePushforwardAb f') q).app _
  have : IsIso ((smallEtaleAdjunctionAb f').counit.app (((smallEtalePushforwardAb h).rightDerived
      q).obj ((smallEtalePullbackAb e').obj G))) := inferInstance
  exact ⟨(smallEtaleStalkAb _).mapIso eR ≪≫ ((smallEtalePullbackStalkAbIso f' x').app _).symm ≪≫
    (smallEtaleStalkAb x').mapIso (asIso ((smallEtaleAdjunctionAb f').counit.app _))⟩

/-- Smooth base change for the constant sheaf `ℤ/ℓ`, along `𝐀¹_E ≅ (𝐀¹_F)_E`. -/
theorem nonempty_stalk_baseChange_iso_const {F E : Type u} [Field F] [Field E] [Algebra F E]
    {ℓ : ℕ} (hℓ0 : 0 < ℓ) (hℓE : IsUnit (ℓ : E)) (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x' : Spec (.of Ω) ⟶ Limits.pullback (Purity.specMap F E) (affineLine F ↘ Spec (.of F))) :
    Nonempty ((smallEtaleStalkAb x').obj (((smallEtalePushforwardAb
        (SeparableBaseChange.baseChangeMap (affineLine F ↘ Spec (.of F)) (punctured F).ι
          (Purity.specMap F E))).rightDerived q).obj
        ((smallEtalePullbackAb (Purity.puncturedProj F E)).obj
          (constZMod (punctured F).toScheme ℓ))) ≅
      (smallEtaleStalkAb (x' ≫ (Purity.affineLineBaseChangeIso F E).hom)).obj
        (((smallEtalePushforwardAb (punctured E).ι).rightDerived q).obj
          (constZMod (punctured E).toScheme ℓ))) := by
  let ψ := Purity.affineLineBaseChangeIso F E
  let ψ₀ := Purity.puncturedBaseChangeIso F E
  let h := SeparableBaseChange.baseChangeMap (affineLine F ↘ Spec (.of F)) (punctured F).ι
    (Purity.specMap F E)
  have sq : IsPullback h ψ₀.hom ψ.hom (punctured E).ι :=
    IsPullback.of_vert_isIso ⟨(Purity.puncturedBaseChangeIso_hom_ι F E).symm⟩
  have : IsSeparated (punctured E).ι := IsSeparated.isSeparated_of_mono _
  have : QuasiSeparated (punctured E).ι := AlgebraicGeometry.IsSeparated.instQuasiSeparated _
  have hN' : IsUnit ((ℓ : ℤ) : Γ(affineLine E, ⊤)) := by
    exact_mod_cast Purity.isUnit_natCast_globalSections_of_over (ℓ := ℓ)
      (affineLine E ↘ Spec (.of E)) hℓE
  have hb := SmoothBaseChange.isIso_higherBaseChangeMapAb_app_of_smooth ψ.hom h ψ₀.hom
    (punctured E).ι sq (constZMod (punctured E).toScheme ℓ)
    (fun t a => ⟨ℓ, hℓ0, hN', Purity.nsmul_eq_zero_stalk_of_nsmul_id
      (nsmul_id_constZMod _ ℓ) t a⟩) q
  let eG' : (smallEtalePullbackAb (Purity.puncturedProj F E)).obj
      (constZMod (punctured F).toScheme ℓ) ≅
      (smallEtalePullbackAb ψ₀.hom).obj (constZMod (punctured E).toScheme ℓ) :=
    ((smallEtalePullbackAbConstantSheafIso (Purity.puncturedProj F E)).app _) ≪≫
      ((smallEtalePullbackAbConstantSheafIso ψ₀.hom).app _).symm
  exact ⟨(smallEtaleStalkAb x').mapIso
    (((smallEtalePushforwardAb h).rightDerived q).mapIso eG') ≪≫
    ((smallEtaleStalkAb x').mapIso (@asIso _ _ _ _ _ hb)).symm ≪≫
    ((smallEtalePullbackStalkAbIso ψ.hom x').app _)⟩

end Descent

/-- **(Descent)** For `K` separably closed, `ℓ` invertible, the stalk of `R^q j_* Λ` at a
geometric point over the origin is isomorphic to the stalk of `R^q j'_* Λ` at a geometric point
over the origin of `𝐀¹_L`, for an *algebraically closed* field `L` (a closure of `K`).
Proof: as `natCard_stalk_rightDerived_one_rootsOfUnity` in `AffineLineStalkCount`, but for
a general degree `q` and the constant sheaf `Λ` (which is its own pullback). -/
theorem exists_algClosed_stalk_iso_rightDerived_const [IsSepClosed K] {ℓ : ℕ} (hℓ0 : 0 < ℓ)
    (hℓ : IsUnit (ℓ : K)) (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ affineLine K)
    (hx : Set.range x.base ⊆ ((punctured K : Set (affineLine K)))ᶜ) :
    ∃ (L : Type u) (_ : Field L) (_ : IsAlgClosed L) (_ : IsUnit (ℓ : L)) (Ω' : Type u)
      (_ : Field Ω') (_ : IsSepClosed Ω') (y : Spec (.of Ω') ⟶ affineLine L),
      Set.range y.base ⊆ ((punctured L : Set (affineLine L)))ᶜ ∧
      Nonempty ((smallEtaleStalkAb x).obj
        (((smallEtalePushforwardAb (punctured K).ι).rightDerived q).obj
          (constZMod (punctured K).toScheme ℓ)) ≅
        (smallEtaleStalkAb y).obj
        (((smallEtalePushforwardAb (punctured L).ι).rightDerived q).obj
          (constZMod (punctured L).toScheme ℓ))) := by
  let L := AlgebraicClosure K
  have hNL : IsUnit (ℓ : L) := by simpa using hℓ.map (algebraMap K L)
  let π := Spec.map (CommRingCat.ofHom (algebraMap Ω (AlgebraicClosure Ω)))
  obtain ⟨e1⟩ := Purity.nonempty_stalk_comp_iso_stalk
    (((smallEtalePushforwardAb (punctured K).ι).rightDerived q).obj
      (constZMod (punctured K).toScheme ℓ)) x π
  let : Algebra K (AlgebraicClosure Ω) :=
    (Spec.preimage ((π ≫ x) ≫ (affineLine K ↘ Spec (.of K)))).hom.toAlgebra
  have : Module.IsTorsionFree K L :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap K L).injective
  have : Module.IsTorsionFree K (AlgebraicClosure Ω) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap K (AlgebraicClosure Ω)).injective
  let φ' : L →ₐ[K] AlgebraicClosure Ω := IsAlgClosed.lift
  have w' : Spec.map (CommRingCat.ofHom (φ' : L →+* AlgebraicClosure Ω)) ≫
      Purity.specMap K L = (π ≫ x) ≫ (affineLine K ↘ Spec (.of K)) := by
    rw [Purity.spec_map_comp_specMap φ']
    exact Spec.map_preimage _
  let y' := pullback.lift _ _ w'
  have hy' : y' ≫ pullback.snd (Purity.specMap K L) (affineLine K ↘ Spec (.of K)) = π ≫ x :=
    pullback.lift_snd _ _ _
  have hπx : Set.range (π ≫ x).base ⊆ ((punctured K : Set (affineLine K)))ᶜ := by
    rintro _ ⟨p, rfl⟩
    exact hx ⟨π.base p, rfl⟩
  refine ⟨L, inferInstance, inferInstance, hNL, AlgebraicClosure Ω, inferInstance, inferInstance,
    y' ≫ (Purity.affineLineBaseChangeIso K L).hom, 
    Purity.range_comp_affineLineBaseChangeIso_subset K L y' (by rw [hy']; exact hπx), ?_⟩
  obtain ⟨e2⟩ := nonempty_stalk_comp_snd_iso_of_isSepClosed q
    (constZMod (punctured K).toScheme ℓ) y'
  obtain ⟨e3⟩ := nonempty_stalk_baseChange_iso_const hℓ0 hNL q y'
  rw [hy'] at e2
  exact ⟨e1.symm ≪≫ e2 ≪≫ e3⟩

/-- **(Sorried, `q = 0`)** Over an algebraically closed field, `j_* Λ = Λ` on `𝐀¹` (by
`affineLineConstantUnitIso`), so its stalks are `ℤ/ℓ`. -/
theorem finite_stalk_rightDerived_zero_const {L : Type u} [Field L] [IsAlgClosed L] {ℓ : ℕ}
    (hℓ0 : 0 < ℓ) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ affineLine L) :
    Finite ((smallEtaleStalkAb y).obj
      (((smallEtalePushforwardAb (punctured L).ι).rightDerived 0).obj
        (constZMod (punctured L).toScheme ℓ))) := by
  haveI : NeZero ℓ := ⟨hℓ0.ne'⟩
  letI : HasDerivedCategory (Sheaf (punctured L).toScheme.smallEtaleTopology Ab.{u + 1}) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (Sheaf (affineLine L).smallEtaleTopology Ab.{u + 1}) :=
    HasDerivedCategory.standard _
  have : IsIntegral (affineLine L) :=
    IsIntegral.of_isIso (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (CommRingCat.of L)).inv
  have := isNormal_affineLine L
  obtain ⟨⟨x, hx⟩⟩ := nonempty_punctured L
  have := isIso_constantSheafDirectImageMap_opensι (punctured L) ⟨x, hx⟩ (ULift.{u + 1} (ZMod ℓ))
  have : PreservesFiniteLimits (smallEtalePushforwardAb (punctured L).ι) :=
    have := (smallEtaleAdjunctionAb (punctured L).ι).rightAdjoint_preservesLimits
    inferInstance
  have hunit : IsIso (Stacks.RightDerivedPlus.rightDerivedZeroUnit
      (smallEtalePushforwardAb (punctured L).ι) (constZMod (punctured L).toScheme ℓ)) :=
    Stacks.RightDerivedPlus.isIso_rightDerivedZeroUnit _ _
  let e : (constantSheaf (affineLine L).smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))) ≅
      ((smallEtalePushforwardAb (punctured L).ι).rightDerived 0).obj
        (constZMod (punctured L).toScheme ℓ) :=
    asIso (constantSheafDirectImageMap.{u, 0} (punctured L).ι (ULift.{u + 1} (ZMod ℓ))) ≪≫
      @asIso _ _ _ _ (Stacks.RightDerivedPlus.rightDerivedZeroUnit
        (smallEtalePushforwardAb (punctured L).ι) (constZMod (punctured L).toScheme ℓ)) hunit ≪≫
      (Stacks.DerivedIndexing.rightDerivedIso (smallEtalePushforwardAb (punctured L).ι) 0).symm.app _
  let f := ((smallEtaleStalkAb y).mapIso e).symm ≪≫
    Sites.constantSheafFiberIso (Scheme.pointSmallEtale y) (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))
  exact Finite.of_equiv _ f.addCommGroupIsoToAddEquiv.toEquiv.symm

/-- **(Sorried, `q = 1`)** Over an algebraically closed field with `ℓ` invertible, `Λ ≅ μ_ℓ`
and the stalk of `R¹ j_* μ_ℓ` has `ℓ` elements
(`Purity.natCard_stalk_rightDerived_one_rootsOfUnity`). -/
theorem finite_stalk_rightDerived_one_const {L : Type u} [Field L] [IsAlgClosed L] {ℓ : ℕ}
    (hℓ0 : 0 < ℓ) (hℓ : IsUnit (ℓ : L)) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ affineLine L)
    (hy : Set.range y.base ⊆ ((punctured L : Set (affineLine L)))ᶜ) :
    Finite ((smallEtaleStalkAb y).obj
      (((smallEtalePushforwardAb (punctured L).ι).rightDerived 1).obj
        (constZMod (punctured L).toScheme ℓ))) := by
  obtain ⟨e⟩ := Stacks.Kummer.nonempty_constantSheaf_iso_rootsOfUnitySheaf.{u, 0} L
    ((punctured L).ι ≫ (affineLine L ↘ Spec (.of L))) ℓ hℓ0 hℓ
    (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))) ⟨AddEquiv.ulift⟩
  have hc := natCard_stalk_rightDerived_one_rootsOfUnity_of_isAlgClosed L hℓ0 hℓ y hy
  let e' := (smallEtaleStalkAb y).mapIso
    (((smallEtalePushforwardAb (punctured L).ι).rightDerived 1).mapIso e)
  have h2 : Nat.card ((smallEtaleStalkAb y).obj
      (((smallEtalePushforwardAb (punctured L).ι).rightDerived 1).obj
        (constZMod (punctured L).toScheme ℓ))) = ℓ := by
    exact (Nat.card_congr e'.addCommGroupIsoToAddEquiv.toEquiv).trans hc
  exact Nat.finite_of_card_ne_zero (by rw [h2]; omega)

/-- Over an algebraically closed field, `R^q j_* Λ = 0` for `q ≥ 2` and `Λ = ℤ/ℓ`, `ℓ > 0`
(`isZero_rightDerived_pushforward_of_isAffineHom_of_dim_le_one`, `𝐆_m` an affine curve). -/
theorem isZero_rightDerived_const_of_two_le {L : Type u} [Field L] [IsAlgClosed L] {ℓ : ℕ}
    (hℓ0 : 0 < ℓ) (q : ℕ) (hq : 2 ≤ q) :
    IsZero (((smallEtalePushforwardAb (punctured L).ι).rightDerived q).obj
        (constZMod (punctured L).toScheme ℓ)) := by
  have hdim : topologicalKrullDim (punctured L).toScheme ≤ 1 :=
    (SmoothBaseChange.topologicalKrullDim_le_of_etale (punctured L).ι).trans
      (SmoothBaseChange.topologicalKrullDim_affineLine_spec L)
  have : IsAffineHom (punctured L).ι := isAffineHom_of_isAffine _
  haveI : NeZero ℓ := ⟨hℓ0.ne'⟩
  haveI : Finite (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))) :=
    inferInstanceAs (Finite (ULift.{u + 1} (ZMod ℓ)))
  exact isZero_rightDerived_pushforward_of_isAffineHom_of_dim_le_one L (punctured L).ι
    ((punctured L).ι ≫ (affineLine L ↘ Spec (.of L))) hdim _
    (Stacks.Torsion.torsionSheafProperty_constantSheaf _ (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))) q hq

/-- **The stalks of `R^q j_* Λ` at the origin are finite.** -/
theorem finite_stalk_rightDerived_const [IsSepClosed K] {ℓ : ℕ} (hℓ0 : 0 < ℓ) (hℓ : IsUnit (ℓ : K))
    (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ affineLine K)
    (hx : Set.range x.base ⊆ ((punctured K : Set (affineLine K)))ᶜ) :
    Finite ((smallEtaleStalkAb x).obj
      (((smallEtalePushforwardAb (punctured K).ι).rightDerived q).obj
        (constZMod (punctured K).toScheme ℓ))) := by
  obtain ⟨L, _, _, hL, Ω', _, _, y, hy, ⟨e⟩⟩ :=
    exists_algClosed_stalk_iso_rightDerived_const hℓ0 hℓ q x hx
  haveI : Finite ((smallEtaleStalkAb y).obj
      (((smallEtalePushforwardAb (punctured L).ι).rightDerived q).obj
        (constZMod (punctured L).toScheme ℓ))) := by
    rcases q with _ | _ | q
    · exact finite_stalk_rightDerived_zero_const hℓ0 y
    · exact finite_stalk_rightDerived_one_const hℓ0 hL y hy
    · haveI : Subsingleton ((smallEtaleStalkAb y).obj
          (((smallEtalePushforwardAb (punctured L).ι).rightDerived (q + 2)).obj
            (constZMod (punctured L).toScheme ℓ))) :=
        ((smallEtaleStalkAb y).map_isZero
          (isZero_rightDerived_const_of_two_le (L := L) hℓ0 (q + 2) (by omega)))|> AddCommGrpCat.subsingleton_of_isZero
      exact inferInstance
  exact Finite.of_equiv _ e.addCommGroupIsoToAddEquiv.toEquiv.symm

/-- **(Sorried)** Squaring `t ↦ t²` on `𝐀¹_K` is finite (`K[t]` is free of rank `2` over `K[t²]`). -/
instance isFinite_squareMap : IsFinite (squareMap K) := by
  let ι := ULift.{u} (Fin 1)
  let e := AffineSpace.SpecIso ι (CommRingCat.of K)
  let φ : CommRingCat.of (MvPolynomial ι K) ⟶ CommRingCat.of (MvPolynomial ι K) :=
    CommRingCat.ofHom (MvPolynomial.aeval (fun i : ι => (MvPolynomial.X i ^ 2 : MvPolynomial ι K))).toRingHom
  have hφC : ∀ a : K, φ.hom (MvPolynomial.C a) = MvPolynomial.C a := by intro a; simp [φ]
  have hφX : ∀ i : ι, φ.hom (MvPolynomial.X i) = MvPolynomial.X i ^ 2 := by intro i; simp [φ]
  have hφ : φ.hom.Finite := by
    refine RingHom.IsIntegral.to_finite ?_ ?_
    · intro x
      induction x using MvPolynomial.induction_on with
      | C a =>
        refine ⟨Polynomial.X - Polynomial.C (MvPolynomial.C a), Polynomial.monic_X_sub_C _, ?_⟩
        simp [Polynomial.eval₂_sub, hφC]
      | add p q hp hq => exact hp.add _ hq
      | mul_X p i hp =>
        refine hp.mul _ ⟨Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X i),
          Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
        simp [Polynomial.eval₂_sub, hφX]
    · refine RingHom.FiniteType.of_comp_finiteType (f := MvPolynomial.C (σ := ι) (R := K)) ?_
      have : φ.hom.comp (MvPolynomial.C (σ := ι) (R := K)) = MvPolynomial.C := by
        exact RingHom.ext hφC
      rw [this]
      exact (RingHom.finiteType_algebraMap (A := K) (B := MvPolynomial ι K)).2 inferInstance
  have hsq : e.inv ≫ squareMap K = Spec.map φ ≫ e.inv := by
    apply AffineSpace.hom_ext
    · have : φ.hom.comp (MvPolynomial.C (σ := ι) (R := K)) = MvPolynomial.C := by
        exact RingHom.ext hφC
      have h1 : e.inv ≫ squareMap K ≫ affineLine K ↘ Spec (.of K) = Spec.map (CommRingCat.ofHom MvPolynomial.C) :=
        by rw [show squareMap K ≫ affineLine K ↘ Spec (.of K) = affineLine K ↘ Spec (.of K) from
          AffineSpace.homOfVector_over _ _]; exact AffineSpace.SpecIso_inv_over _
      rw [Category.assoc, h1, Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext this.symm
    · intro i
      obtain ⟨i⟩ := i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      have hs : (squareMap K).appTop (AffineSpace.coord (Spec (.of K)) ⟨0⟩) = coordinate K ^ 2 :=
        AffineSpace.homOfVector_appTop_coord _ _ _
      have hc : AffineSpace.coord (Spec (.of K)) (⟨0⟩ : ι) = coordinate K := rfl
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
      change e.inv.appTop ((squareMap K).appTop (AffineSpace.coord (Spec (.of K)) (⟨0⟩ : ι))) =
        (Spec.map φ).appTop (e.inv.appTop (AffineSpace.coord (Spec (.of K)) (⟨0⟩ : ι)))
      have h2 : e.inv.appTop (coordinate K) = (Scheme.ΓSpecIso (.of (MvPolynomial ι K))).inv (MvPolynomial.X ⟨0⟩) :=
        AffineSpace.SpecIso_inv_appTop_coord _ _
      rw [hs, hc, map_pow, h2]
      have h3 := Scheme.ΓSpecIso_inv_naturality φ
      have h4 := congrArg (fun f => f.hom (MvPolynomial.X (⟨0⟩ : ι))) h3
      change (Scheme.ΓSpecIso (.of (MvPolynomial ι K))).inv.hom (φ.hom (MvPolynomial.X ⟨0⟩)) =
        (Spec.map φ).appTop ((Scheme.ΓSpecIso (.of (MvPolynomial ι K))).inv.hom (MvPolynomial.X ⟨0⟩)) at h4
      rw [← h4, hφX, map_pow]
  have : squareMap K = e.hom ≫ Spec.map φ ≫ e.inv := by
    rw [← hsq]; simp
  rw [this]
  haveI : IsFinite (Spec.map φ) := (IsFinite.SpecMap_iff φ).2 hφ
  infer_instance

/-- **(Sorried)** Over the origin, the squaring map has a unique geometric lift: a geometric point
`x` of `𝐀¹_K` over the origin satisfies `x ≫ squareMap = x`, and any `g` with
`g ≫ squareMap = x` equals `x` (as `g(t)² = 0` forces `g(t) = 0`). -/
theorem squareMap_lift_unique {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ affineLine K)
    (hx : Set.range x.base ⊆ ((punctured K : Set (affineLine K)))ᶜ) :
    x ≫ squareMap K = x ∧ ∀ g : Spec (.of Ω) ⟶ affineLine K, g ≫ squareMap K = x → g = x := by
  have hs : squareMap K ≫ affineLine K ↘ Spec (.of K) = affineLine K ↘ Spec (.of K) :=
    AffineSpace.homOfVector_over _ _
  have hsq : ∀ {Z : Scheme.{u}} (g : Z ⟶ affineLine K),
      (g ≫ squareMap K).appTop (coordinate K) = (g.appTop (coordinate K)) ^ 2 := by
    intro Z g
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    have h : (squareMap K).appTop (coordinate K) = coordinate K ^ 2 :=
      AffineSpace.homOfVector_appTop_coord _ _ _
    erw [h]
    exact map_pow _ _ _
  have h0 : x.appTop (coordinate K) = 0 := by
    have : (Spec (.of Ω)).basicOpen (x.appTop (coordinate K)) = ⊥ := by
      rw [← Scheme.preimage_basicOpen_top]
      refine eq_bot_iff.2 fun p hp => ?_
      exact absurd hp (hx ⟨p, rfl⟩)
    exact (basicOpen_eq_bot_iff _).1 this
  have key : ∀ g : Spec (.of Ω) ⟶ affineLine K, g.appTop (coordinate K) = 0 → 
      (g ≫ affineLine K ↘ Spec (.of K) = x ≫ affineLine K ↘ Spec (.of K)) → g = x := by
    intro g hg hover
    refine AffineSpace.hom_ext hover fun i => ?_
    obtain rfl : i = ⟨0⟩ := Subsingleton.elim _ _
    exact hg.trans h0.symm
  refine ⟨?_, fun g hg => ?_⟩
  · refine (key (x ≫ squareMap K) ?_ ?_)
    · rw [hsq, h0]; simp
    · rw [Category.assoc, hs]
  · have h1 : g.appTop (coordinate K) ^ 2 = 0 := by rw [← hsq, hg, h0]
    refine key g (IsReduced.eq_zero _ ⟨2, h1⟩) ?_
    rw [← hg, Category.assoc, hs]

/-- `D(t²) = D(t)`. -/
theorem squarePreimage_eq_punctured : squarePreimage K = punctured K := by
  have h : (squareMap K).appTop (coordinate K) = coordinate K ^ 2 :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  rw [squarePreimage, Scheme.preimage_basicOpen_top, h]
  exact Scheme.basicOpen_pow (X := affineLine K) (U := ⊤) (f := coordinate K) (n := 2)
    (by norm_num)

/-- The complement of `𝐆_m = D(t)` in `𝐀¹_K` has at most one point (the origin `V(t) = {(t)}`). -/
theorem eq_of_not_mem_punctured {q q' : affineLine K} (h : q ∉ punctured K)
    (h' : q' ∉ punctured K) : q = q' := by
  let ι := ULift.{u} (Fin 1)
  let e := AffineSpace.SpecIso ι (CommRingCat.of K)
  have hc : coordinate K = e.hom.appTop ((Scheme.ΓSpecIso (.of (MvPolynomial ι K))).inv
      (MvPolynomial.X ⟨0⟩)) := by
    have h2 : e.inv.appTop (coordinate K) =
        (Scheme.ΓSpecIso (.of (MvPolynomial ι K))).inv (MvPolynomial.X ⟨0⟩) :=
      AffineSpace.SpecIso_inv_appTop_coord _ _
    rw [← h2, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    simp
  have key : ∀ q : affineLine K, q ∉ punctured K →
      (MvPolynomial.X ⟨0⟩ : MvPolynomial ι K) ∈ (e.hom.base q).asIdeal := by
    intro q hq
    by_contra hX
    apply hq
    change q ∈ (affineLine K).basicOpen (coordinate K)
    rw [hc, ← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]
    exact hX
  have hI : ∀ q : affineLine K, q ∉ punctured K → ∀ f : MvPolynomial ι K,
      f ∈ (e.hom.base q).asIdeal ↔ MvPolynomial.constantCoeff f = 0 := by
    intro q hq f
    have hP := (e.hom.base q).isPrime
    have hX := key q hq
    have hsub : f - MvPolynomial.C (MvPolynomial.constantCoeff f) ∈ (e.hom.base q).asIdeal := by
      have : f - MvPolynomial.C (MvPolynomial.constantCoeff f) ∈
          Ideal.span (MvPolynomial.X '' (Set.univ : Set ι)) := by
        rw [MvPolynomial.mem_ideal_span_X_image]
        intro m hm
        have hm0 : m ≠ 0 := by
          rintro rfl
          simp [MvPolynomial.constantCoeff_eq] at hm
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hm0
        exact ⟨i, Set.mem_univ _, by simpa using hi⟩
      refine Ideal.span_le.2 ?_ this
      rintro _ ⟨i, -, rfl⟩
      obtain rfl : i = ⟨0⟩ := Subsingleton.elim _ _
      exact hX
    constructor
    · intro hf
      have hC : MvPolynomial.C (MvPolynomial.constantCoeff f) ∈ (e.hom.base q).asIdeal := by
        have := (e.hom.base q).asIdeal.sub_mem hf hsub
        simpa using this
      by_contra hne
      apply hP.ne_top
      rw [Ideal.eq_top_iff_one]
      have hu : IsUnit (MvPolynomial.C (MvPolynomial.constantCoeff f) : MvPolynomial ι K) :=
        (isUnit_iff_ne_zero.2 hne).map MvPolynomial.C
      exact (Ideal.eq_top_of_isUnit_mem _ hC hu) ▸ Submodule.mem_top
    · intro h0
      have := hsub
      rwa [h0, map_zero, sub_zero] at this
  have : e.hom.base q = e.hom.base q' := by
    refine PrimeSpectrum.ext (Ideal.ext fun f => ?_)
    rw [hI q h, hI q' h']
  exact (ConcreteCategory.injective_of_mono_of_preservesPullback e.hom.base) this
    
/-- The fibre of the squaring map `t ↦ t²` over a point of the origin locus is a single point:
if `t² = 0` in a residue field then `t = 0`. (Point-level companion of `squareMap_lift_unique`.) -/
theorem squareMap_point_unique {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ affineLine K)
    (hx : Set.range x.base ⊆ ((punctured K : Set (affineLine K)))ᶜ) (p : affineLine K)
    (hp : (squareMap K).base p = x.base (IsLocalRing.closedPoint Ω)) :
    p = x.base (IsLocalRing.closedPoint Ω) := by
  have ho : x.base (IsLocalRing.closedPoint Ω) ∉ punctured K := hx ⟨_, rfl⟩
  refine eq_of_not_mem_punctured (fun hpm => ho ?_) ho
  have : p ∈ squarePreimage K := by rw [squarePreimage_eq_punctured]; exact hpm
  rw [← hp]
  exact this

/-- **(Sorried)** The base change of the squaring map along a geometric point `x` of `𝐀¹` over
the origin (with `x ≫ squareMap = x`) has a single point: it is `Spec Ω[t]/(t²)`, since `t² = 0`
forces `t` to be nilpotent. -/
theorem squareMap_uniqueLiftPoint {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ affineLine K)
    (hx : Set.range x.base ⊆ ((punctured K : Set (affineLine K)))ᶜ)
    (hs1 : x ≫ squareMap K = x) : UniqueLiftPoint (squareMap K) x x hs1 := by
  have hs : squareMap K ≫ affineLine K ↘ Spec (.of K) = affineLine K ↘ Spec (.of K) :=
    AffineSpace.homOfVector_over _ _
  have h0 : x.appTop (coordinate K) = 0 := by
    have : (Spec (.of Ω)).basicOpen (x.appTop (coordinate K)) = ⊥ := by
      rw [← Scheme.preimage_basicOpen_top]
      refine eq_bot_iff.2 fun p hp => ?_
      exact absurd hp (hx ⟨p, rfl⟩)
    exact (basicOpen_eq_bot_iff _).1 this
  intro q
  set L := (pullback (squareMap K) x).residueField q
  set ι : Spec L ⟶ pullback (squareMap K) x := (pullback (squareMap K) x).fromSpecResidueField q
  set a := ι ≫ pullback.fst (squareMap K) x
  set b := ι ≫ pullback.snd (squareMap K) x
  have hab : a ≫ squareMap K = b ≫ x := by
    simp only [a, b, Category.assoc]; rw [pullback.condition]
  have hsq : (a ≫ squareMap K).appTop (coordinate K) = (a.appTop (coordinate K)) ^ 2 := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    have h : (squareMap K).appTop (coordinate K) = coordinate K ^ 2 :=
      AffineSpace.homOfVector_appTop_coord _ _ _
    erw [h]
    exact map_pow _ _ _
  have ha0 : a.appTop (coordinate K) = 0 := by
    refine IsReduced.eq_zero _ ⟨2, ?_⟩
    rw [← hsq, hab, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h0]
    simp
  have haeq : a = b ≫ x := by
    refine AffineSpace.hom_ext ?_ fun i => ?_
    · rw [← hs, ← Category.assoc, hab]; simp [hs]
    · obtain rfl : i = ⟨0⟩ := Subsingleton.elim _ _
      have hb : (b ≫ x).appTop (coordinate K) = 0 := by
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
        change b.appTop (x.appTop (coordinate K)) = 0
        rw [h0]; simp
      exact ha0.trans hb.symm
  have hι : ι = b ≫ pullback.lift x (𝟙 _) (by simpa using hs1) := by
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst]; exact haeq
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id]
  have hq : q = ι.base (default : Spec L) := (Scheme.fromSpecResidueField_apply q _).symm
  rw [hq, hι]
  have : b.base (default : Spec L) = IsLocalRing.closedPoint Ω := Subsingleton.elim _ _
  change (b ≫ _).base _ = _
  rw [Scheme.Hom.comp_base, TopCat.comp_app]
  exact congrArg _ this

/-- Isomorphic abelian groups have equal cardinalities. -/
theorem natCard_eq_of_iso' {A B : AddCommGrpCat.{u + 1}} (e : A ≅ B) : Nat.card A = Nat.card B :=
  Nat.card_congr e.addCommGroupIsoToAddEquiv.toEquiv

/-- The stalk cardinality of `R^q ι_* Λ` only depends on the open `ι : U ⟶ 𝐀¹` up to equality. -/
theorem natCard_stalk_rightDerived_open_congr {ℓ : ℕ} (q : ℕ) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ affineLine K) (U : (affineLine K).Opens) (h : U = punctured K) :
    Nat.card ((smallEtaleStalkAb x).obj
      (((smallEtalePushforwardAb U.ι).rightDerived q).obj (constZMod U.toScheme ℓ))) =
    Nat.card ((smallEtaleStalkAb x).obj
      (((smallEtalePushforwardAb (punctured K).ι).rightDerived q).obj
        (constZMod (punctured K).toScheme ℓ))) := by
  subst h
  rfl

/-- Compatibility square for the Kummer double cover: the double cover followed by the inclusion of the punctured line equals the inclusion of the square preimage followed by the squaring map. -/
theorem kummerDoubleCover_comp_ι :
    kummerDoubleCover K ≫ (punctured K).ι = (squarePreimage K).ι ≫ squareMap K :=
  morphismRestrict_ι _ _

/-- **(Input B)** `R^q j_* π_* Λ` and `R^q j_* Λ` have stalks of the same cardinality at
the origin (`π̄_*` is exact and `π̄` is a universal homeomorphism, `j ∘ π = π̄ ∘ j'`). -/
theorem natCard_stalk_rightDerived_doubleCover [IsSepClosed K] {ℓ : ℕ} (hℓ0 : 0 < ℓ)
    (hℓ : IsUnit (ℓ : K)) (hodd : Odd ℓ)
    (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ affineLine K)
    (hx : Set.range x.base ⊆ ((punctured K : Set (affineLine K)))ᶜ) :
    Nat.card ((smallEtaleStalkAb x).obj
      (((smallEtalePushforwardAb (punctured K).ι).rightDerived q).obj
        ((smallEtalePushforwardAb (kummerDoubleCover K)).obj
          (constZMod (squarePreimage K).toScheme ℓ)))) =
    Nat.card ((smallEtaleStalkAb x).obj
      (((smallEtalePushforwardAb (punctured K).ι).rightDerived q).obj
        (constZMod (punctured K).toScheme ℓ))) := by
  rw [← natCard_stalk_rightDerived_open_congr (K := K) (ℓ := ℓ) q x _
    (squarePreimage_eq_punctured (K := K))]
  haveI : IsIntegralHom (kummerDoubleCover K) := inferInstanceAs (IsIntegralHom (squareMap K ∣_ _))
  haveI : IsIntegralHom (squareMap K) := inferInstance
  let Λ := constZMod (squarePreimage K).toScheme ℓ
  -- `R^q j_* π_* Λ ≅ R^q (π ≫ j)_* Λ ≅ s_* R^q ι_*Λ`
  have e1 := (integralCompRightDerivedIso (kummerDoubleCover K) (punctured K).ι q).app Λ
  have e2 := (rightDerivedCompIntegralIso (squarePreimage K).ι (squareMap K) q).app Λ
  obtain ⟨hs1, hs2⟩ := squareMap_lift_unique x hx
  obtain ⟨e3⟩ := nonempty_stalk_pushforward_iso_of_unique_lift (squareMap K) x x hs1
    (squareMap_uniqueLiftPoint x hx hs1)
    (((smallEtalePushforwardAb (squarePreimage K).ι).rightDerived q).obj Λ)
  have heq := kummerDoubleCover_comp_ι (K := K)
  rw [heq] at e1
  exact natCard_eq_of_iso' ((smallEtaleStalkAb x).mapIso (e1 ≪≫ e2.symm) ≪≫ e3)

/-- **Quadratic Kummer sheaf has no local cohomology at the branch point (SS21-K1).** -/
theorem vanishesAtOrigin_of_isQuadraticKummerSheaf [IsSepClosed K] {ℓ : ℕ} (hℓ0 : 0 < ℓ)
    (hℓ : IsUnit (ℓ : K)) (hodd : Odd ℓ)
    {L : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hL : IsQuadraticKummerSheaf K ℓ L) : VanishesAtOrigin K L := by
  intro q Ω _ _ x hx
  obtain ⟨e⟩ := hL
  let G := (smallEtalePushforwardAb (punctured K).ι).rightDerived q ⋙ smallEtaleStalkAb x
  haveI : G.Additive := inferInstance
  haveI : PreservesFiniteBiproducts G := Functor.preservesFiniteBiproductsOfAdditive G
  haveI : PreservesBinaryBiproducts G :=
    preservesBinaryBiproducts_of_preservesBiproducts G
  let A := G.obj (constZMod (punctured K).toScheme ℓ)
  let B := G.obj L
  have hfin : Finite A := finite_stalk_rightDerived_const hℓ0 hℓ q x hx
  have hcard := natCard_stalk_rightDerived_doubleCover hℓ0 hℓ hodd q x hx
  have e2 : G.obj ((smallEtalePushforwardAb (kummerDoubleCover K)).obj
      (constZMod (squarePreimage K).toScheme ℓ)) ≅ AddCommGrpCat.of (A × B) :=
    G.mapIso e ≪≫ G.mapBiprod _ _ ≪≫ AddCommGrpCat.biprodIsoProd A B
  have h1 : Nat.card (G.obj ((smallEtalePushforwardAb (kummerDoubleCover K)).obj
      (constZMod (squarePreimage K).toScheme ℓ))) = Nat.card A * Nat.card B := by
    rw [Nat.card_congr e2.addCommGroupIsoToAddEquiv.toEquiv]
    exact Nat.card_prod A B
  have hA : Nat.card A ≠ 0 := (Nat.card_pos (α := A)).ne'
  have hB : Nat.card B = 1 := by
    have : Nat.card A * Nat.card B = Nat.card A * 1 := by
      rw [← h1, mul_one]; exact hcard
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hA) this
  haveI : Subsingleton B := (Nat.card_eq_one_iff_unique.1 hB).1
  exact AddCommGrpCat.isZero_of_subsingleton B

/-- The quadratic Kummer sheaf with `ℤ/ℓ` coefficients is killed by `ℓ`. -/
theorem nsmul_id_of_isQuadraticKummerSheaf {ℓ : ℕ}
    {L : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hL : IsQuadraticKummerSheaf K ℓ L) : ℓ • 𝟙 L = 0 := by
  obtain ⟨e⟩ := hL
  have h1 : ℓ • 𝟙 ((smallEtalePushforwardAb (kummerDoubleCover K)).obj (constZMod _ ℓ)) = 0 := by
    have := congrArg (fun f => (smallEtalePushforwardAb (kummerDoubleCover K)).map f)
      (nsmul_id_constZMod (squarePreimage K).toScheme ℓ)
    simpa [Functor.map_nsmul] using this
  have h3 : ℓ • 𝟙 (constZMod (punctured K).toScheme ℓ ⊞ L) = 0 := by
    calc ℓ • 𝟙 (constZMod (punctured K).toScheme ℓ ⊞ L) = ℓ • (e.inv ≫ e.hom) := by
          rw [e.inv_hom_id]
      _ = e.inv ≫ (ℓ • 𝟙 ((smallEtalePushforwardAb (kummerDoubleCover K)).obj
            (constZMod (squarePreimage K).toScheme ℓ))) ≫ e.hom := by
          simp [Preadditive.comp_nsmul, Preadditive.nsmul_comp]
      _ = 0 := by rw [h1]; simp
  have h2 : ℓ • 𝟙 L = 0 := by
    calc ℓ • 𝟙 L = ℓ • ((biprod.inr : L ⟶ constZMod (punctured K).toScheme ℓ ⊞ L) ≫ biprod.snd) := by simp
      _ = (biprod.inr : L ⟶ constZMod (punctured K).toScheme ℓ ⊞ L) ≫ (ℓ • 𝟙 (constZMod (punctured K).toScheme ℓ ⊞ L)) ≫ biprod.snd := by
          simp [Preadditive.comp_nsmul, Preadditive.nsmul_comp]
      _ = 0 := by rw [h3]; simp
  exact h2

/-- **(Torsion)** The quadratic Kummer sheaf with `ℤ/ℓ` coefficients, `ℓ` invertible in
`K`, has stalks which are torsion of orders invertible on `𝐀¹_K`: it is a direct summand of
`π_* Λ`, and `Λ` is `ℓ`-torsion (`isPrimeToCharacteristicTorsion_of_directImage`,
`LocallyAnnihilated` is stable under summands and finite pushforward). -/
theorem hasTorsionOrdersInvertibleOn_of_isQuadraticKummerSheaf {ℓ : ℕ} (hℓ0 : 0 < ℓ)
    (hℓ : IsUnit (ℓ : K))
    {L : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hL : IsQuadraticKummerSheaf K ℓ L) :
    HasTorsionOrdersInvertibleOn (affineLine K) L := by
  have h2 := nsmul_id_of_isQuadraticKummerSheaf hL
  have hu : IsUnit (ℓ : Γ(affineLine K, ⊤)) := by
    have := hℓ.map ((affineLine K ↘ Spec (.of K)).appTop.hom.comp
      (Scheme.ΓSpecIso (.of K)).inv.hom)
    simpa using this
  intro U x
  have hx : ℓ • x = 0 := by
    have key : ∀ n : ℕ, ((n • 𝟙 L : L ⟶ L).hom.app (op U)) x = n • x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [succ_nsmul, Sheaf.Hom.add_app, succ_nsmul]
        simp [ih]
    have := congrArg (fun φ => φ.hom.app (op U) x) h2
    simpa [key] using this
  exact ⟨⊤, GrothendieckTopology.top_mem _ _, fun V f _ =>
    ⟨ℓ, ⟨hℓ0, hu⟩, by rw [← map_nsmul, hx, map_zero]⟩⟩

/-- **Smooth-divisor version of the local vanishing (K1c).** Let `x : X ⟶ 𝐀¹_K` be smooth,
`U = x⁻¹(𝐆_m)` with `j : U ⟶ X`, and `L_U = (x|_U)^* L` the pullback of a sheaf `L` on `𝐆_m`
with torsion of orders invertible on `𝐀¹_K`. If all stalks of `R^q j_* L` (on `𝐀¹`) vanish at the
origin, then all stalks of `R^q j_* L_U` vanish at geometric points of `X` over `{x = 0}`.
This is smooth base change `x^* R^q j_* L ≅ R^q j_* (x|_U)^* L`. -/
theorem isZero_stalk_rightDerived_pullback_of_smooth {X : Scheme.{u}} (x : X ⟶ affineLine K)
    [Smooth x]
    {L : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hLt : HasTorsionOrdersInvertibleOn (affineLine K) L) (hL : VanishesAtOrigin K L)
    (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)
    (hz : Set.range (z ≫ x).base ⊆ ((punctured K : Set (affineLine K)))ᶜ) :
    IsZero ((smallEtaleStalkAb z).obj
      (((smallEtalePushforwardAb (x ⁻¹ᵁ punctured K).ι).rightDerived q).obj
        ((smallEtalePullbackAb (x ∣_ punctured K)).obj L))) := by
  have sq : IsPullback (x ⁻¹ᵁ punctured K).ι (x ∣_ punctured K) x (punctured K).ι :=
    (isPullback_morphismRestrict x (punctured K)).flip
  haveI : IsIso ((higherBaseChangeMapAb x (punctured K).ι (x ⁻¹ᵁ punctured K).ι
      (x ∣_ punctured K) sq.w q).app L) :=
    isIso_higherBaseChangeMapAb_app_of_quasiCompact_of_smooth (punctured K).ι x
      (x ⁻¹ᵁ punctured K).ι (x ∣_ punctured K) sq L hLt q
  have h0 := hL q (z ≫ x) hz
  have h1 : IsZero ((smallEtaleStalkAb z).obj
      ((smallEtalePullbackAb x).obj
        (((smallEtalePushforwardAb (punctured K).ι).rightDerived q).obj L))) :=
    h0.of_iso ((smallEtalePullbackStalkAbIso x z).app _)
  exact h1.of_iso ((smallEtaleStalkAb z).mapIso (asIso ((higherBaseChangeMapAb x
    (punctured K).ι (x ⁻¹ᵁ punctured K).ι (x ∣_ punctured K) sq.w q).app L))).symm

/-- Quadratic Kummer sheaf version of `isZero_stalk_rightDerived_pullback_of_smooth`. -/
theorem isZero_stalk_rightDerived_pullback_of_isQuadraticKummerSheaf [IsSepClosed K] {ℓ : ℕ}
    (hℓ0 : 0 < ℓ) (hℓ : IsUnit (ℓ : K)) (hodd : Odd ℓ) {X : Scheme.{u}}
    (x : X ⟶ affineLine K) [Smooth x]
    {L : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hL : IsQuadraticKummerSheaf K ℓ L)
    (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)
    (hz : Set.range (z ≫ x).base ⊆ ((punctured K : Set (affineLine K)))ᶜ) :
    IsZero ((smallEtaleStalkAb z).obj
      (((smallEtalePushforwardAb (x ⁻¹ᵁ punctured K).ι).rightDerived q).obj
        ((smallEtalePullbackAb (x ∣_ punctured K)).obj L))) :=
  isZero_stalk_rightDerived_pullback_of_smooth x
    (hasTorsionOrdersInvertibleOn_of_isQuadraticKummerSheaf hℓ0 hℓ hL)
    (vanishesAtOrigin_of_isQuadraticKummerSheaf hℓ0 hℓ hodd hL) q z hz

end ChowlaDraft
