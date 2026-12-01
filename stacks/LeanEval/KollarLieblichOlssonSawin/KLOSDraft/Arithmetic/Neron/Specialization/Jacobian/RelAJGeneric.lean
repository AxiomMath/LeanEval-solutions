module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelAJModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelAJAway
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.CurveAJ
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Main

set_option maxSynthPendingDepth 3

/-!
# Spreading out the generic Jacobian over `k[X]_{f a}` (piece (i) of `exists_modelAJ`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec

open KLOS.MordellWeil.Weak (GenericFibreG modelHomG genBaseHom)

section Generic

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f f' : k[X]}
  [IsDomain (Localization.Away f)]

/-- The identification of the generic fibre of the abelian scheme `𝒥/Spec A'` with the Jacobian `G.J`
of the generic curve (`K = Frac A`, `g : A → A'` the localization map): group isomorphisms
`𝒥(ψ') ≅ G.J(φ)` natural in the field `L`. -/
structure GenericIso (c : Chart p f) (π : T ⟶ U)
    (G : CurveAJ (baseFibreπ c π (algebraMap (Localization.Away f)
      (FractionRing (Localization.Away f)))))
    (g : Localization.Away f →+* Localization.Away f')
    (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))) [GrpObj 𝒥] where
  e : ∀ {L : Type u} [Field L] (ψ' : Localization.Away f' →+* L)
    (φ : FractionRing (Localization.Away f) →+* L),
    φ.comp (algebraMap (Localization.Away f) (FractionRing (Localization.Away f))) =
      ψ'.comp g → (PtsAt 𝒥 ψ' ≃* PtsAt G.J φ)
  natural : ∀ {L L' : Type u} [Field L] [Field L'] (ρ : L →+* L')
    (ψ' : Localization.Away f' →+* L) (φ : FractionRing (Localization.Away f) →+* L)
    (hφ : φ.comp (algebraMap (Localization.Away f) (FractionRing (Localization.Away f))) =
      ψ'.comp g)
    (ψ'' : Localization.Away f' →+* L') (φ'' : FractionRing (Localization.Away f) →+* L')
    (hφ'' : φ''.comp (algebraMap (Localization.Away f) (FractionRing (Localization.Away f))) =
      ψ''.comp g)
    (h : ρ.comp ψ' = ψ'') (h' : ρ.comp φ = φ'') (w : PtsAt 𝒥 ψ'),
    e ψ'' φ'' hφ'' (PtsAt.map 𝒥 ρ h w) = PtsAt.map G.J ρ h' (e ψ' φ hφ w)

/-- Transport of points along an equality of structure maps. -/
def ptsCongr {A B : Type u} [CommRing A] [CommRing B] (J : Over (Spec (CommRingCat.of A)))
    [GrpObj J] {ψ₁ ψ₂ : A →+* B} (h : ψ₁ = ψ₂) : PtsAt J ψ₁ ≃* PtsAt J ψ₂ := h ▸ MulEquiv.refl _

end Generic

section Main

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- **(i) Spreading out the generic Jacobian** (proved from the EXTERNAL
`Weak.Spreading.exists_abelianScheme_spread_general`).  For the Jacobian `G.J` of the generic curve
of the chart `c` (`K = Frac A`, `A = k[X]_f`) there are `f' = f·a ≠ 0`, the restricted chart
`c' = c|_{A_{a}}` (`c'.ι = Spec g ≫ c.ι`, `g : A → A'` the localization map, `A' = k[X]_{f'}`) and an
abelian scheme `𝒥/Spec A'` with generic fibre `G.J` (`GenericIso`).

Proof: `exists_abelianScheme_spread_general` (`R = A`, `K = K' = Frac A`), `exists_away_model` (`A_s ≅ k[X]_{f a}`
as `A`-algebras), `Chart.restrict`, and transport of the natural identification `GenericFibreG` to `GenericIso`
(`ptsCongr`). -/
theorem exists_spread_away (h : Setting k U T j π) {f : k[X]} (hf : f ≠ 0)
    (c : Chart (j ≫ P1.toSpec k) f) [IsDomain (Localization.Away f)]
    (G : CurveAJ (baseFibreπ c π (algebraMap (Localization.Away f)
      (FractionRing (Localization.Away f))))) :
    ∃ (f' : k[X]) (_ : f' ≠ 0) (c' : Chart (j ≫ P1.toSpec k) f')
      (g : Localization.Away f →+* Localization.Away f') (_ : Function.Injective g)
      (_ : c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι)
      (_ : g.comp (algebraMap k[X] (Localization.Away f)) = algebraMap k[X] (Localization.Away f'))
      (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))) (_ : GrpObj 𝒥)
      (_ : IsCommMonObj 𝒥) (_ : IsAbelianScheme 𝒥), Nonempty (GenericIso c π G g 𝒥) := by
  classical
  set A := Localization.Away f with hA
  set K := FractionRing A with hK
  obtain ⟨s, hs, H⟩ := KLOS.MordellWeil.Weak.Spreading.exists_abelianScheme_spread_general
    (R := A) (K := K) (K' := K) G.J
  obtain ⟨a, ha, g, hg, hginj, hloc⟩ := exists_away_model hf s hs
  have hfa : f * a ≠ 0 := mul_ne_zero hf ha
  haveI := isDomain_away hfa
  letI : Algebra A (Localization.Away (f * a)) := g.toAlgebra
  haveI := hloc
  have hunit : IsUnit (algebraMap k[X] K (f * a)) := by
    refine isUnit_iff_ne_zero.2 ?_
    have hinj : Function.Injective (algebraMap k[X] K) := by
      have : algebraMap k[X] K = (algebraMap A K).comp (algebraMap k[X] A) := rfl
      rw [this]
      exact (IsFractionRing.injective A K).comp
        (IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors hf))
    exact fun h => hfa (hinj (by simpa using h))
  let gK : Localization.Away (f * a) →+* K := IsLocalization.Away.lift (f * a) hunit
  letI : Algebra (Localization.Away (f * a)) K := gK.toAlgebra
  have hKg : gK.comp g = algebraMap A K := by
    refine IsLocalization.ringHom_ext (R := k[X]) (Submonoid.powers f) ?_
    refine RingHom.ext fun x => ?_
    show gK (g (algebraMap k[X] A x)) = algebraMap A K (algebraMap k[X] A x)
    have h1 : g (algebraMap k[X] A x) = algebraMap k[X] (Localization.Away (f * a)) x :=
      RingHom.congr_fun hg x
    rw [h1]
    exact RingHom.congr_fun (IsLocalization.Away.lift_comp (f * a) hunit) x
  haveI : IsScalarTower A (Localization.Away (f * a)) K :=
    IsScalarTower.of_algebraMap_eq fun x => (RingHom.congr_fun hKg x).symm
  obtain ⟨𝒜, i1, i2, i3, ⟨GF⟩⟩ := H (Localization.Away (f * a))
  refine ⟨f * a, hfa, Chart.restrict c a g hg rfl s, g, hginj, rfl, hg, 𝒜, i1, i2, i3, ⟨?_⟩⟩
  have psi_eq : ∀ {L : Type u} [Field L] (ψ' : Localization.Away (f * a) →+* L)
      (φ : K →+* L), φ.comp (algebraMap A K) = ψ'.comp g → ψ' = φ.comp gK := by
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

end KLOS.Neron.Spec

end
