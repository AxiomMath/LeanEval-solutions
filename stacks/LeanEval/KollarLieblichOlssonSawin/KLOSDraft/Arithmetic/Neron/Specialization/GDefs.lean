module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.GSetting
public import StacksFrontier.RingTheory.Smooth.RegularRing

set_option maxSynthPendingDepth 3

/-!
# Generalised base: charts over a regular `k`-domain (port of `Specialization/Defs.lean`)

`IsGBase k Ab`: the base ring `Ab` of a chart is a regular domain of finite type over `k` (the case
`Ab = k[X]_f` of the original development is `isGBase_away`).  `Chart p Ab` is an open immersion
`Spec Ab ⟶ U` over `k`; `Chart.pt c φ` is the rational point attached to a `k`-point `φ : Ab → k`.
All ported files (`G*.lean`) live in namespace `KLOS.Neron.Spec.G`, which shadows the original one.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

universe u

namespace KLOS.Neron.Spec.G

variable {k : Type u} [Field k]

/-- The base ring of a generalised chart: a regular domain of finite type over `k`. -/
class IsGBase (k : Type u) [Field k] (Ab : Type u) [CommRing Ab] [Algebra k Ab] : Prop where
  isDomain : IsDomain Ab
  isRegularRing : IsRegularRing Ab
  finiteType : Algebra.FiniteType k Ab

attribute [instance] IsGBase.isDomain IsGBase.isRegularRing IsGBase.finiteType

/-- A chart of `U` over `k`: an open immersion `Spec Ab ⟶ U` compatible with the structure maps. -/
structure Chart {U : Scheme.{u}} (p : U ⟶ Spec (.of k)) (Ab : Type u) [CommRing Ab] [Algebra k Ab]
    [IsGBase k Ab] where
  ι : Spec (CommRingCat.of Ab) ⟶ U
  [isOpenImmersion : IsOpenImmersion ι]
  comp : ι ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k Ab))

attribute [instance] Chart.isOpenImmersion

/-- The rational point of `U` given by a `k`-point `φ : Ab → k` of the chart. -/
def Chart.pt {U : Scheme.{u}} {p : U ⟶ Spec (.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab]
    [IsGBase k Ab] (c : Chart p Ab) (φ : Ab →ₐ[k] k) : RatPt p :=
  ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c.ι, by
    rw [Category.assoc, c.comp, ← Spec.map_comp]
    have : CommRingCat.ofHom (algebraMap k Ab) ≫ CommRingCat.ofHom φ.toRingHom =
        𝟙 (CommRingCat.of k) := by
      ext x
      simp
    rw [this, Spec.map_id]⟩

end KLOS.Neron.Spec.G

end
