module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GPiecesDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Restrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GFieldAJBridge

set_option maxSynthPendingDepth 3

/-!
# Route R2: definitions (`CoverData`, `PoincareData`, `GoodAt`, ...)

Split off from `RelPicR2.lean` so that the leaf files `RelPicR2_<Leaf>.lean` can import them.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.G.R2

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)

section Defs

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]

/-- A finite étale faithfully flat cover `Spec B → D(a) ⊂ Spec A'` (`A' = k[X]_f`) over which the
fibration `π : T → U` has a section. -/
structure CoverData (c : Chart p Ab) (π : T ⟶ U) where
  a : Ab
  ha : a ≠ 0
  B : Type u
  [commRing : CommRing B]
  [isDomain : IsDomain B]
  [alg : Algebra (Ab) B]
  [algAway : Algebra (Localization.Away a) B]
  [tower : IsScalarTower (Ab) (Localization.Away a) B]
  finite : Module.Finite (Localization.Away a) B
  etale : Algebra.Etale (Localization.Away a) B
  faithfullyFlat : Module.FaithfullyFlat (Localization.Away a) B
  σ : Spec (CommRingCat.of B) ⟶ T
  hσ : σ ≫ π = Spec.map (CommRingCat.ofHom (algebraMap (Ab) B)) ≫ c.ι

attribute [instance] CoverData.commRing CoverData.isDomain CoverData.alg CoverData.algAway CoverData.tower
  CoverData.finite CoverData.etale CoverData.faithfullyFlat

/-- The structure map `A' → B` of a cover is injective (`A'` is a domain, `A'_a` a localization,
`B` faithfully flat over `A'_a`). -/
theorem CoverData.algebraMap_injective {c : Chart p Ab} {π : T ⟶ U} [IsDomain (Ab)]
    (cov : CoverData c π) : Function.Injective (algebraMap (Ab) cov.B) := by
  rw [IsScalarTower.algebraMap_eq (Ab) (Localization.Away cov.a) cov.B]
  exact (FaithfulSMul.algebraMap_injective (Localization.Away cov.a) cov.B).comp
    (IsLocalization.injective (Localization.Away cov.a)
      (powers_le_nonZeroDivisors_of_noZeroDivisors cov.ha))

/-- `T_R = T ×_U Spec R` for a ring map `ψ : k[X]_f → R`. -/
abbrev relFibre (c : Chart p Ab) (π : T ⟶ U) {R : Type u} [CommRing R]
    (ψ : Ab →+* R) : Scheme.{u} :=
  pullback π (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι)

/-- `T_R ⟶ Spec R`. -/
abbrev relπ (c : Chart p Ab) (π : T ⟶ U) {R : Type u} [CommRing R]
    (ψ : Ab →+* R) : relFibre c π ψ ⟶ Spec (CommRingCat.of R) :=
  pullback.snd _ _

/-- `T_B ×_B 𝒥_B`, the scheme carrying the Poincaré bundle. -/
abbrev prodScheme (c : Chart p Ab) (π : T ⟶ U) (𝒥 : Over (Spec (CommRingCat.of (Ab))))
    [GrpObj 𝒥] (R : Type u) [CommRing R] [Algebra (Ab) R] : Scheme.{u} :=
  pullback (relπ c π (algebraMap (Ab) R)) (restrictGrpObj R 𝒥).hom

variable (c : Chart p Ab) (π : T ⟶ U) (𝒥 : Over (Spec (CommRingCat.of (Ab)))) [GrpObj 𝒥]
  {R : Type u} [CommRing R] [Algebra (Ab) R] {L : Type u} [Field L]

/-- The map `T_L ⟶ T_B` for a field point `β : B → L`. -/
def clsAux (β : R →+* L) :
    baseFibre c π (β.comp (algebraMap (Ab) R)) ⟶
      relFibre c π (algebraMap (Ab) R) :=
  pullback.lift (baseFibreι c π (β.comp (algebraMap (Ab) R)))
    (baseFibreπ c π (β.comp (algebraMap (Ab) R)) ≫ Spec.map (CommRingCat.ofHom β))
    (by
      have hc : baseFibreι c π (β.comp (algebraMap (Ab) R)) ≫ π =
          baseFibreπ c π (β.comp (algebraMap (Ab) R)) ≫
            (Spec.map (CommRingCat.ofHom (β.comp (algebraMap (Ab) R))) ≫ c.ι) :=
        pullback.condition
      rw [hc]; simp only [Category.assoc]; rw [← Spec.map_comp_assoc]; rfl)

/-- The map `T_L ⟶ T_B ×_B 𝒥_B` attached to a field point `β : B → L` and `b ∈ 𝒥(β ∘ ψ)`. -/
def clsMap (β : R →+* L) (b : PtsAt 𝒥 (β.comp (algebraMap (Ab) R))) :
    baseFibre c π (β.comp (algebraMap (Ab) R)) ⟶ prodScheme c π 𝒥 R :=
  pullback.lift (clsAux c π β)
    (baseFibreπ c π (β.comp (algebraMap (Ab) R)) ≫
      ((restrictPts 𝒥 β).symm b).left) (by
      have hb := Over.w ((restrictPts 𝒥 β).symm b)
      simp only [Over.mk_hom] at hb
      rw [Category.assoc, hb]
      exact pullback.lift_snd _ _ _)

/-- The classifying map `cls_β : 𝒥(β∘ψ) → Pic(T_β)`, `b ↦ b^*PB` (as a map of sets). -/
def cls (PB : (prodScheme c π 𝒥 R).picardGroup) (β : R →+* L)
    (b : PtsAt 𝒥 (β.comp (algebraMap (Ab) R))) :
    (baseFibre c π (β.comp (algebraMap (Ab) R))).picardGroup :=
  pullbackPicardHom (clsMap c π 𝒥 β b) PB

/-- The classifying map transported along an equation `β ∘ ψ₀ = ψ`. -/
def clsFor (PB : (prodScheme c π 𝒥 R).picardGroup) (β : R →+* L)
    (ψ : Ab →+* L) (hψ : β.comp (algebraMap (Ab) R) = ψ)
    (b : PtsAt 𝒥 ψ) : (baseFibre c π ψ).picardGroup := by
  subst hψ; exact cls c π 𝒥 PB β b

/-- **`PB` is a Poincaré bundle at the field point `β`**: `b ↦ b^*PB` is a group isomorphism
`𝒥(β∘ψ₀) ≅ Pic⁰(T_β)` (`T_β` has a point, `σ ∘ β`, so `Pic⁰(T_β) = Pic⁰_{T/L}(L)`). -/
def GoodAt (PB : (prodScheme c π 𝒥 R).picardGroup) (β : R →+* L) : Prop :=
  (∀ b, cls c π 𝒥 PB β b ∈ picDegZero (baseFibreπ c π (β.comp (algebraMap (Ab) R)))) ∧
  (∀ b b', cls c π 𝒥 PB β (b * b') = cls c π 𝒥 PB β b + cls c π 𝒥 PB β b') ∧
  Function.Injective (cls c π 𝒥 PB β) ∧
  ∀ x ∈ picDegZero (baseFibreπ c π (β.comp (algebraMap (Ab) R))),
    ∃ b, cls c π 𝒥 PB β b = x

/-- **Poincaré data**: a cover with section `cov` over which the abelian scheme `𝒥` carries a
Poincaré bundle `PB` on `T_B ×_B 𝒥_B`, good at all generic field points `β : B → L`
(`β ∘ ψ₀` injective) and independent of the choice of `β` over a given generic `A'`-point
(`genericInv`; without it L4 is false: take `B = B₁ × B₂` with `PB` and `PB^{-1}` on the factors). -/
structure PoincareData (c : Chart p Ab) (π : T ⟶ U)
    (𝒥 : Over (Spec (CommRingCat.of (Ab)))) [GrpObj 𝒥] where
  cov : CoverData c π
  PB : (prodScheme c π 𝒥 cov.B).picardGroup
  generic : ∀ {L : Type u} [Field L] (β : cov.B →+* L),
    Function.Injective (β.comp (algebraMap (Ab) cov.B)) →
    EssFT (β.comp (algebraMap (Ab) cov.B)) → GoodAt c π 𝒥 PB β
  /-- At generic points over the same `A'`-point the classifying maps coincide (they are
  `aj^{-1} ∘ E`, independent of the point `β` of the cover). -/
  genericInv : ∀ {L : Type u} [Field L] (β β' : cov.B →+* L) (ψ : Ab →+* L)
    (hβ : β.comp (algebraMap (Ab) cov.B) = ψ)
    (hβ' : β'.comp (algebraMap (Ab) cov.B) = ψ),
    Function.Injective ψ → EssFT ψ → ∀ b : PtsAt 𝒥 ψ,
      clsFor c π 𝒥 PB β ψ hβ b = clsFor c π 𝒥 PB β' ψ hβ' b

end Defs

end KLOS.Neron.Spec.G.R2

end
