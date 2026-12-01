module

public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Basic
public import LeanEval.Chowla.ChowlaDraft.Etale.ModuleTrace
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Variants
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafTransport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesCtfPullback
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleRestrictionInverseImage

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Pulling back Kummer sheaves along maps `Spec (k[x][1/G]) ⟶ U`

(Split off from `Central.lean` so that `FrobeniusDatum.lean` can use it.)

* `exists_retraction_unit_kummerCoverHom`: the unit `Λ ⟶ π_* π⁻¹ Λ` of the double cover has a
  retraction (`2` invertible).
* `exists_kummerSheaf_pullback_aux`: for `p : U_G ⟶ A.U` and a unit `g` of `Γ(A.U)` with
  `p^#(g) u² = G`, the `(-1)`-part `L` of the cover `y² = g` satisfies the cover isomorphism and
  `L_G ≅ p⁻¹ L`.
-/

@[expose] public section

namespace ChowlaDraft
namespace LocalModel

universe u

variable {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]

open ChowlaDraft CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- **(Sorried, task)** For the degree-two finite étale cover `π : y² = g` of the affine `A.U`
(`2` invertible, `ℓ ≠ 2`) the adjunction unit `Λ ⟶ π_* π⁻¹ Λ` has a retraction
(`½ · trace`, where the trace is the counit of `π_* ⊣ π⁻¹ = π^!`; the composite
`Λ → π_*π⁻¹Λ → Λ` is multiplication by the degree `2`, checked on stalks). -/
theorem exists_retraction_unit_kummerCoverHom {t r : ℕ} (A : GenPosArrangement k t r)
    (hℓ2 : ℓ ≠ 2) (g : Γ(A.U, ⊤)ˣ) (h2 : IsUnit (2 : Γ(A.U, ⊤))) :
    ∃ ρ : (etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj
          (ExtensionTorsor.unitSheaf (X := A.U) ℓ)) ⟶ ExtensionTorsor.unitSheaf (X := A.U) ℓ,
      (etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).unit.app
        (ExtensionTorsor.unitSheaf (X := A.U) ℓ) ≫ ρ = 𝟙 _ := by
  have hfin : IsFinite (A.kummerCoverHom g) := by
    unfold GenPosArrangement.kummerCoverHom
    have := ChowlaDraft.QuadraticCover.isFinite_coverHom (G := (g : Γ(A.U, ⊤)))
    infer_instance
  have het : Etale (A.kummerCoverHom g) := by
    unfold GenPosArrangement.kummerCoverHom
    have := ChowlaDraft.QuadraticCover.etale_coverHom h2 g.isUnit
    infer_instance
  haveI := A.isFiniteLocallyFreeOfRank_kummerCoverHom g
  haveI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have h2ℓ : IsUnit (((2 : ℕ)) : ZMod ℓ) := by
    refine IsUnit.mk0 _ ?_
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) Nat.prime_two).1 h
    exact hℓ2 this
  exact exists_retraction_unit_of_isFiniteLocallyFreeOfRank (A.kummerCoverHom g) 2 ℓ
    (by norm_num) h2ℓ _

open ChowlaDraft CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- General form of `exists_kummerSheaf_pullback`, for any general-position arrangement `A` and
any `G`. -/
theorem exists_kummerSheaf_pullback_aux {t r : ℕ} (A : GenPosArrangement k t r) {n : ℕ}
    (hℓ2 : ℓ ≠ 2) (hk : ringChar k ≠ 2) (G : MvPolynomial (Fin n) k)
    (p : Kummer.U k G ⟶ A.U) (g : Γ(A.U, ⊤)ˣ) (u : (PrincipalOpenRing k n G)ˣ)
    (h2 : IsUnit (2 : Γ(A.U, ⊤)))
    (hpg : (Scheme.ΓSpecIso (.of (PrincipalOpenRing k n G))).hom
          (p.appTop (g : Γ(A.U, ⊤))) * (u : PrincipalOpenRing k n G) ^ 2 =
      algebraMap (MvPolynomial (Fin n) k) (PrincipalOpenRing k n G) G) :
    ∃ L : EtaleModules.{u, 0} (ZMod ℓ) A.U,
      Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring
          (g : Γ(A.U, ⊤))))) ℓ) ≅ ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L) ∧
      Nonempty (Kummer.kummerSheaf k ℓ G hk ≅ (etaleModuleInverseImage.{u, 0} (ZMod ℓ) p).obj L) := by
  have hfin : IsFinite (A.kummerCoverHom g) := by
    unfold GenPosArrangement.kummerCoverHom
    have := ChowlaDraft.QuadraticCover.isFinite_coverHom (G := (g : Γ(A.U, ⊤)))
    infer_instance
  have het : Etale (A.kummerCoverHom g) := by
    unfold GenPosArrangement.kummerCoverHom
    have := ChowlaDraft.QuadraticCover.etale_coverHom h2 g.isUnit
    infer_instance
  let Λ := ExtensionTorsor.unitSheaf (X := A.U) ℓ
  let un := (etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).unit.app Λ
  refine ⟨Limits.cokernel un, ?_, ?_⟩
  · obtain ⟨ρ, hρ⟩ := exists_retraction_unit_kummerCoverHom (ℓ := ℓ) A hℓ2 g h2
    let S : ShortComplex (EtaleModules.{u, 0} (ZMod ℓ) A.U) :=
      ShortComplex.mk un (Limits.cokernel.π un) (Limits.cokernel.condition un)
    have hS : S.Exact := ShortComplex.exact_cokernel un
    haveI : Epi S.g := inferInstanceAs (Epi (Limits.cokernel.π un))
    let sp := ShortComplex.Splitting.ofExactOfRetraction S hS ρ hρ inferInstance
    exact ⟨(etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).mapIso
      (unitSheafInverseImageIso (ℓ := ℓ) (A.kummerCoverHom g)).symm ≪≫ sp.isoBinaryBiproduct⟩
  · -- base change along `p`
    let φ0 : Γ(A.U, ⊤) ⟶ CommRingCat.of (PrincipalOpenRing k n G) :=
      p.appTop ≫ (Scheme.ΓSpecIso (.of (PrincipalOpenRing k n G))).hom
    have hq : p ≫ A.U.isoSpec.hom = Spec.map φ0 := by
      have h1 := Scheme.toSpecΓ_naturality p
      have h0 : (Kummer.U k G).toSpecΓ = Spec.map (Scheme.ΓSpecIso (.of (PrincipalOpenRing k n G))).hom :=
        (SpecMap_ΓSpecIso_hom _).symm
      rw [h0] at h1
      show p ≫ A.U.toSpecΓ = _
      rw [h1, ← Spec.map_comp]
    have hp : p = Spec.map φ0 ≫ A.U.isoSpec.inv := by
      rw [← hq]; simp
    obtain ⟨g', hg'⟩ := ChowlaDraft.KummerBridge.exists_isPullback_coverHom
      (G := (g : Γ(A.U, ⊤))) φ0.hom
    have t : IsPullback (𝟙 _) (ChowlaDraft.QuadraticCover.coverHom (g : Γ(A.U, ⊤)))
        (A.kummerCoverHom g) A.U.isoSpec.inv :=
      IsPullback.of_horiz_isIso ⟨by simp [GenPosArrangement.kummerCoverHom]⟩
    have sq : IsPullback g' (ChowlaDraft.QuadraticCover.coverHom (φ0.hom (g : Γ(A.U, ⊤))))
        (A.kummerCoverHom g) p := by
      rw [hp]
      simpa using hg'.paste_horiz t
    obtain ⟨e₁⟩ := ChowlaDraft.KummerBridge.nonempty_inverseImage_cokernel_unit_iso (ZMod ℓ)
      (A.kummerCoverHom g) p g' _ sq Λ
    let e₂ : (etaleModuleInverseImage.{u, 0} (ZMod ℓ) p).obj Λ ≅ Kummer.constSheaf ℓ (Kummer.U k G) :=
      (etaleModuleInverseImageConstantIso.{u, 0} (ZMod ℓ) p).app
        (ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))
    let e₃ := e₁ ≪≫ Limits.cokernel.mapIso _ _ e₂
      ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
          (ChowlaDraft.QuadraticCover.coverHom (φ0.hom (g : Γ(A.U, ⊤)))) ⋙
        etaleModuleDirectImage.{u, 0} (ZMod ℓ)
          (ChowlaDraft.QuadraticCover.coverHom (φ0.hom (g : Γ(A.U, ⊤))))).mapIso e₂)
      ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ)
          (ChowlaDraft.QuadraticCover.coverHom (φ0.hom (g : Γ(A.U, ⊤))))).unit.naturality
        e₂.hom).symm
    exact ⟨(Kummer.cokernelUnitCoverSqIso ℓ (G := φ0.hom (g : Γ(A.U, ⊤))) u
      (G'' := algebraMap _ _ G) hpg.symm (Kummer.constSheaf ℓ (Kummer.U k G))).symm ≪≫ e₃.symm⟩

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- **(Sub-lemma, moved here from MonicConcentration.)** Transport of a sheaf along an isomorphism of schemes:
if `F ≅ (e⁻¹)⁻¹ L'` then `e|_* F ≅ L'` (restriction along `e` is the inverse image along `e`). -/
theorem nonempty_restriction_iso_of_iso {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} (e : X ≅ Y)
    (F : EtaleModules.{u, 0} (ZMod ℓ) Y) (L' : EtaleModules.{u, 0} (ZMod ℓ) X)
    (h : Nonempty (F ≅ (etaleModuleInverseImage.{u, 0} (ZMod ℓ) e.inv).obj L')) :
    Nonempty ((etaleModuleRestriction.{u, 0} (ZMod ℓ) e.hom).obj F ≅ L') := by
  obtain ⟨h⟩ := h
  haveI : Etale e.hom := inferInstance
  exact ⟨((etaleModuleInverseImageRestrictionIso.{u, 0} (ZMod ℓ) e.hom).symm.app F) ≪≫
    (etaleModuleInverseImage.{u, 0} (ZMod ℓ) e.hom).mapIso h ≪≫
    ((etaleModuleInverseImageCompIso.{u, 0} (ZMod ℓ) e.hom e.inv).app L').symm ≪≫
    (eqToIso (congrArg (fun m => (etaleModuleInverseImage.{u, 0} (ZMod ℓ) m).obj L')
      e.hom_inv_id)) ≪≫ (etaleModuleInverseImageIdIso.{u, 0} (ZMod ℓ) X).app L'⟩

end LocalModel
end ChowlaDraft
