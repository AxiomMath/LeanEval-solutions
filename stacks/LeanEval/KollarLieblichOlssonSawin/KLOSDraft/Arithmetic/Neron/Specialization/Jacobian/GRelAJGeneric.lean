module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GBaseNormal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GPiecesDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.CurveAJ
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Main

set_option maxSynthPendingDepth 3

/-!
# Spreading out the generic Jacobian over `Ab[1/s]` (piece (i) of `exists_modelAJ`), generalised base

Port of `RelAJGeneric.lean`: the base is a regular `k`-domain `Ab` (`IsGBase`) and the shrunken base is
the localization `Ab[1/s]` (`isGBase_localization`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.G

open KLOS.MordellWeil.Weak (GenericFibreG modelHomG genBaseHom)

section Generic

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)}
  {π : T ⟶ U}
  {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
  {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab']

/-- The identification of the generic fibre of the abelian scheme `𝒥/Spec A'` with the Jacobian `G.J`
of the generic curve (`K = Frac A`, `g : A → A'` the localization map): group isomorphisms
`𝒥(ψ') ≅ G.J(φ)` natural in the field `L`. -/
structure GenericIso (c : Chart p Ab) (π : T ⟶ U)
    (G : CurveAJ (baseFibreπ c π (algebraMap Ab (FractionRing Ab))))
    (g : Ab →+* Ab')
    (𝒥 : Over (Spec (CommRingCat.of Ab'))) [GrpObj 𝒥] where
  e : ∀ {L : Type u} [Field L] (ψ' : Ab' →+* L)
    (φ : FractionRing Ab →+* L),
    φ.comp (algebraMap Ab (FractionRing Ab)) = ψ'.comp g → (PtsAt 𝒥 ψ' ≃* PtsAt G.J φ)
  natural : ∀ {L L' : Type u} [Field L] [Field L'] (ρ : L →+* L')
    (ψ' : Ab' →+* L) (φ : FractionRing Ab →+* L)
    (hφ : φ.comp (algebraMap Ab (FractionRing Ab)) = ψ'.comp g)
    (ψ'' : Ab' →+* L') (φ'' : FractionRing Ab →+* L')
    (hφ'' : φ''.comp (algebraMap Ab (FractionRing Ab)) = ψ''.comp g)
    (h : ρ.comp ψ' = ψ'') (h' : ρ.comp φ = φ'') (w : PtsAt 𝒥 ψ'),
    e ψ'' φ'' hφ'' (PtsAt.map 𝒥 ρ h w) = PtsAt.map G.J ρ h' (e ψ' φ hφ w)

end Generic

/-- Transport of points along an equality of structure maps. -/
def ptsCongr {A B : Type u} [CommRing A] [CommRing B] (J : Over (Spec (CommRingCat.of A)))
    [GrpObj J] {ψ₁ ψ₂ : A →+* B} (h : ψ₁ = ψ₂) : PtsAt J ψ₁ ≃* PtsAt J ψ₂ := h ▸ MulEquiv.refl _

section Main

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)}
  {π : T ⟶ U}

/-- **(i) Spreading out the generic Jacobian** (proved from the EXTERNAL
`Weak.Spreading.exists_abelianScheme_spread_general`).  For the Jacobian `G.J` of the generic curve
of the chart `c` (`K = Frac Ab`) there are `s ≠ 0`, the localization `Ab' = Ab[1/s]`, the restricted
chart `c' = c|_{Ab'}` (`c'.ι = Spec g ≫ c.ι`) and an abelian scheme `𝒥/Spec Ab'` with generic fibre
`G.J` (`GenericIso`). -/
theorem exists_spread_away {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    (c : Chart p Ab)
    (G : CurveAJ (baseFibreπ c π (algebraMap Ab (FractionRing Ab)))) :
    ∃ (Ab' : Type u) (_ : CommRing Ab') (_ : Algebra k Ab') (_ : IsGBase k Ab')
      (c' : Chart p Ab') (g : Ab →+* Ab') (_ : Function.Injective g)
      (_ : c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι)
      (𝒥 : Over (Spec (CommRingCat.of Ab'))) (_ : GrpObj 𝒥)
      (_ : IsCommMonObj 𝒥) (_ : IsAbelianScheme 𝒥), Nonempty (GenericIso c π G g 𝒥) := by
  classical
  set K := FractionRing Ab with hK
  obtain ⟨s, hs, H⟩ := KLOS.MordellWeil.Weak.Spreading.exists_abelianScheme_spread_general
    (R := Ab) (K := K) (K' := K) G.J
  haveI : IsGBase k (Localization.Away s) := isGBase_localization s hs _
  have hunit : IsUnit (algebraMap Ab K s) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective Ab K)).2 hs)
  let g : Ab →+* Localization.Away s := algebraMap Ab (Localization.Away s)
  let gK : Localization.Away s →+* K := IsLocalization.Away.lift s hunit
  letI : Algebra (Localization.Away s) K := gK.toAlgebra
  have hKg : gK.comp g = algebraMap Ab K := IsLocalization.Away.lift_comp s hunit
  haveI : IsScalarTower Ab (Localization.Away s) K :=
    IsScalarTower.of_algebraMap_eq fun x => (RingHom.congr_fun hKg x).symm
  obtain ⟨𝒜, i1, i2, i3, ⟨GF⟩⟩ := H (Localization.Away s)
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom g)) := IsOpenImmersion.of_isLocalization s
  let c' : Chart p (Localization.Away s) :=
    { ι := Spec.map (CommRingCat.ofHom g) ≫ c.ι
      comp := by
        rw [Category.assoc, c.comp, ← Spec.map_comp]
        congr 2 }
  refine ⟨Localization.Away s, inferInstance, inferInstance, inferInstance, c', g,
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hs), rfl,
    𝒜, i1, i2, i3, ⟨?_⟩⟩
  have psi_eq : ∀ {L : Type u} [Field L] (ψ' : Localization.Away s →+* L)
      (φ : K →+* L), φ.comp (algebraMap Ab K) = ψ'.comp g → ψ' = φ.comp gK := by
    intro L _ ψ' φ hφ
    refine IsLocalization.ringHom_ext (Submonoid.powers s) ?_
    show ψ'.comp g = (φ.comp gK).comp g
    rw [hφ.symm, RingHom.comp_assoc, hKg]
  refine
    { e := fun {L} _ ψ' φ hφ => ?_
      natural := ?_ }
  · letI : Algebra K L := φ.toAlgebra
    exact (ptsCongr 𝒜 (psi_eq ψ' φ hφ)).trans
      ((GF.e L).trans (ptsCongr G.J (RingHom.comp_id φ)))
  · intro L L' _ _ ρ ψ' φ hφ ψ'' φ'' hφ'' h h' w
    obtain rfl := psi_eq ψ' φ hφ
    obtain rfl := psi_eq ψ'' φ'' hφ''
    obtain rfl : φ'' = ρ.comp φ := h'.symm
    letI : Algebra K L := φ.toAlgebra
    letI : Algebra K L' := (ρ.comp φ).toAlgebra
    let ρ' : L →ₐ[K] L' := { ρ with commutes' := fun x => rfl }
    have := GF.natural L L' ρ' w
    exact this

end Main

end KLOS.Neron.Spec.G

end
