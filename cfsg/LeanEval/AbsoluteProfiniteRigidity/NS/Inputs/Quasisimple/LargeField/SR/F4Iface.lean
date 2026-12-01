module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.Sl2Field
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.Twisted
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.Suzuki
public import CFSG.LocalAnalysis.SectionRank.LargeRee.Torus
public import CFSG.LieType.Ree.LargeReeBlockCollection

/-!
# Node `lf-SR-F4-iface`: the two rank-one subgroups of `²F₄(2^{2a+1})`

`Γ = ReeTag.F4.reeGamma K a`.  The relative Dynkin diagram has two nodes: `j = 0` (the orbit
`{0,3}`, rank-one group `SL₂(K)`) and `j = 1` (the orbit `{1,2}`, rank-one group `Sz(K)`).
`F4Fact j R` collects what the decomposition node needs of a subgroup `R ≤ Γ`:
it contains the `j`-th fixed orbit unipotent group, the Weyl representative of the `j`-th orbit,
and the one–parameter torus `reeTorus a (fi j)`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  CFSG.SectionRank.LargeRee
  CFSG.SignalizerFunctorTheorem.NearModels.Suzuki

variable {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- What the decomposition needs of the `j`-th rank-one subgroup. -/
@[expose] def F4Fact (a : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime]
    (j : Fin 2) (R : Subgroup (ReeTag.F4.reeGamma K a)) : Prop :=
  (∀ x : ReeTag.F4.reeGamma K a, (x : ModGL ReeTag.F4.tag K) ∈
      ReeTag.F4.reeFixedOrbitUnipotent K a (Fin.cast rfl j) → x ∈ R) ∧
  (∀ x : ReeTag.F4.reeGamma K a, (x : ModGL ReeTag.F4.tag K) =
      canonicalRep (coxeterSystem ReeTag.F4.tag) K (ReeTag.F4.fixedOrbitElement (Fin.cast rfl j)) →
        x ∈ R) ∧
  (∀ (b : Kˣ) (x : ReeTag.F4.reeGamma K a), (x : ModGL ReeTag.F4.tag K) =
      ((ReeTag.F4.reeTorus a (fi ⟨j.val, by omega⟩) b : adjointGroup ReeTag.F4.tag K) :
        ModGL ReeTag.F4.tag K) → x ∈ R)

end NikolovSegal.Quasisimple.LargeField.SR
