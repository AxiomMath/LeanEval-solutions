module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points
public import StacksFrontier.AlgebraicGeometry.Picard.TorsionSmoothProjectiveCurve.Degree

set_option maxSynthPendingDepth 3

/-!
# Relative Jacobian node JD: definitions

* `fibreStructure π u : fibre π u ⟶ Spec k`, the structure morphism of the fibre `T_u`.
* `fibreDegZero π u`: the classes `x ∈ Pic T` whose restriction to the fibre `T_u` has degree `0`
  (degree `Pic(T_u) → ℤ` of `Stacks.Picard.ofSchemeDegree`, which needs `T_u` proper of dimension
  `≤ 1` over `k`; both hold in the `Setting`, and the definition is phrased with `∀` over the two
  hypotheses so that no instance has to be built here: it is vacuous exactly where the degree is
  undefined).
* `degZero c`: the subgroup `P0 ≤ Pic T` of classes of degree `0` on all rational fibres `T_a` of the
  chart `c`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.G

variable {k : Type u} [Field k] {U T : Scheme.{u}}

/-- The structure morphism `T_u ⟶ Spec k` of the fibre of `π` at a rational point `u`. -/
def fibreStructure (π : T ⟶ U) (u : Spec (CommRingCat.of k) ⟶ U) :
    fibre π u ⟶ Spec (CommRingCat.of k) :=
  pullback.snd π u

/-- The classes `x ∈ Pic T` of degree `0` on the fibre `T_u` (`T_u` proper of dimension `≤ 1`). -/
def fibreDegZero (π : T ⟶ U) (u : Spec (CommRingCat.of k) ⟶ U) : AddSubgroup T.picardGroup :=
  AddSubgroup.comap (pullbackPicardHom (fibreι π u))
    (⨅ (hp : IsProper (fibreStructure π u)) (hd : topologicalKrullDim (fibre π u) ≤ 1),
      (@Stacks.Picard.ofSchemeDegree k _ (fibre π u) (fibreStructure π u) hp hd).ker)

/-- `P0 ≤ Pic T`: the classes of degree `0` on every rational fibre `T_a` of the chart `c`. -/
def degZero {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] (c : Chart p Ab) (π : T ⟶ U) :
    AddSubgroup T.picardGroup :=
  ⨅ (φ : Ab →ₐ[k] k), fibreDegZero π (c.pt φ).1

/-- The fibre `T_ψ = T ×_U Spec L` of `π` over the `L`-point `Spec L → Spec A → U` of the chart `c`,
for a ring map `ψ : k[X]_f →+* L`. -/
def baseFibre {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] (c : Chart p Ab) (π : T ⟶ U)
    {L : Type u} [Field L] (ψ : Ab →+* L) : Scheme.{u} :=
  pullback π (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι)

/-- The projection `T_ψ ⟶ T`. -/
def baseFibreι {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] (c : Chart p Ab) (π : T ⟶ U)
    {L : Type u} [Field L] (ψ : Ab →+* L) : baseFibre c π ψ ⟶ T :=
  pullback.fst _ _

/-- The structure morphism `T_ψ ⟶ Spec L`. -/
def baseFibreπ {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] (c : Chart p Ab) (π : T ⟶ U)
    {L : Type u} [Field L] (ψ : Ab →+* L) : baseFibre c π ψ ⟶ Spec (CommRingCat.of L) :=
  pullback.snd _ _

/-- **Comparison of an abelian scheme `J` with the Picard group of the fibres** (the content of
"`J` is the relative `Pic⁰`" that is needed for finite generation of `J(A)`): there is a finite
extension `L` of `Frac k[X]_f` over which `T` has a point, and an injective homomorphism
`J(L) → Pic(T_L)` compatible with `Φ` and the pullback `Pic T → Pic T_L`. -/
def HasPicEmbedding {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] (c : Chart p Ab) (π : T ⟶ U)
    (J : Over (Spec (CommRingCat.of (Ab)))) [GrpObj J]
    (P0 : AddSubgroup T.picardGroup) (Φ : Multiplicative P0 →* Sections J) : Prop :=
  ∃ (L : Type u) (_ : Field L) (φ : FractionRing (Ab) →+* L),
    letI : Algebra (FractionRing (Ab)) L := φ.toAlgebra
    Module.Finite (FractionRing (Ab)) L ∧
    (∃ σ : Spec (CommRingCat.of L) ⟶ T, σ ≫ π =
      Spec.map (CommRingCat.ofHom (φ.comp (algebraMap (Ab)
        (FractionRing (Ab))))) ≫ c.ι) ∧
    ∃ ι : PtsAt J (φ.comp (algebraMap (Ab) (FractionRing (Ab))))
        →* Multiplicative (baseFibre c π (φ.comp (algebraMap (Ab)
          (FractionRing (Ab))))).picardGroup,
      Function.Injective ι ∧ ∀ x : P0,
        ι (PtsAt.ofSection J _ (Φ (Multiplicative.ofAdd x))) =
          Multiplicative.ofAdd (pullbackPicardHom (baseFibreι c π _) (x : T.picardGroup))

end KLOS.Neron.Spec.G

end
