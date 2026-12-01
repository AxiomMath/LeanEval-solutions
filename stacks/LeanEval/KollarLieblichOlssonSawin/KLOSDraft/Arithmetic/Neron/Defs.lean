module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LeanEval.Defs
public import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

set_option maxSynthPendingDepth 3

/-!
# Néron's specialization theorem: definitions (book 8.4.5)

* `P1 k`: the projective line `ℙ¹_k = Proj k[X₀, X₁]`, with structure map `P1.toSpec`.
* `RatPt p`: the `k`-rational points of a `k`-scheme `(U, p : U ⟶ Spec k)`, i.e. sections of `p`.
* `fibre π u`, `fibreι π u`: the fibre `T_u = T ×_U Spec k` of `π : T ⟶ U` at a rational point
  `u`, and its inclusion `T_u ⟶ T`.
* `GeomConnectedFibres π`: every geometric fibre (over every field `L`) is connected.
* `HasFiniteRank G`: `G` contains a finitely generated subgroup of torsion quotient
  (i.e. `G ⊗ ℚ` is finite dimensional).
* `SpecKerTorsion π u`: the kernel of the specialization map `Pic(T) → Pic(T_u)` is torsion
  (equivalently `Pic(T) ⊗ ℚ → Pic(T_u) ⊗ ℚ` is injective).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  KLOS.LeanEvalDefs Stacks.SheafOfModules

universe u

namespace KLOS.Neron

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The projective line `ℙ¹_k`. -/
abbrev P1 (k : Type u) [Field k] : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)

/-- The structure morphism `ℙ¹_k ⟶ Spec k`. -/
def P1.toSpec (k : Type u) [Field k] : P1 k ⟶ Spec (.of k) :=
  projToSpec (MvPolynomial.homogeneousSubmodule (Fin 2) k)

/-- The `k`-rational points of a `k`-scheme `p : U ⟶ Spec k`: the sections of `p`. -/
def RatPt {U : Scheme.{u}} {k : Type u} [Field k] (p : U ⟶ Spec (.of k)) : Type u :=
  {u : Spec (.of k) ⟶ U // u ≫ p = 𝟙 _}

variable {U T : Scheme.{u}} {k : Type u} [Field k]

/-- The fibre `T_u = T ×_U Spec k` of `π : T ⟶ U` over a rational point `u`. -/
def fibre (π : T ⟶ U) (u : Spec (.of k) ⟶ U) : Scheme.{u} := pullback π u

/-- The inclusion `T_u ⟶ T` of a fibre. -/
def fibreι (π : T ⟶ U) (u : Spec (.of k) ⟶ U) : fibre π u ⟶ T := pullback.fst π u

/-- All geometric fibres of `π` are connected. -/
def GeomConnectedFibres (π : T ⟶ U) : Prop :=
  ∀ (L : Type u) [Field L] (y : Spec (.of L) ⟶ U), ConnectedSpace ((pullback π y : Scheme.{u}) : Type u)

/-- An abelian group has finite rank if it has a finitely generated subgroup with torsion quotient
(equivalently `G ⊗ ℚ` is finite dimensional). -/
def HasFiniteRank (G : Type*) [AddCommGroup G] : Prop :=
  ∃ F : AddSubgroup G, F.FG ∧ ∀ x : G, ∃ n : ℕ, 0 < n ∧ n • x ∈ F

/-- The kernel of the specialization map `Pic(T) ⟶ Pic(T_u)` is torsion. -/
def SpecKerTorsion (π : T ⟶ U) (u : Spec (.of k) ⟶ U) : Prop :=
  ∀ x : T.picardGroup, pullbackPicardHom (fibreι π u) x = 0 → IsOfFinAddOrder x

variable (k) in
/-- The hypotheses of Néron's theorem (book 8.4.5): `U ⊊ ℙ¹_k` is a nonempty proper open
subscheme (`j : U ⟶ ℙ¹_k` an open immersion which is not surjective) and `π : T ⟶ U` is a smooth
projective morphism of relative dimension one with geometrically connected fibres.

The properness `U ≠ ℙ¹` is necessary: for `U = ℙ¹`, `T = ℙ¹ × C` and `L = pr₁^* 𝒪(1)` the class `L`
is non-torsion in `Pic T` but restricts trivially to every fibre (book Gap G13). -/
structure Setting (U T : Scheme.{u}) (j : U ⟶ P1 k) (π : T ⟶ U) : Prop where
  isOpenImmersion : IsOpenImmersion j
  nonempty : Nonempty U
  notSurjective : ¬ Function.Surjective j
  smooth : SmoothOfRelativeDimension 1 π
  projective : IsProjectiveMorphism π
  connected : GeomConnectedFibres π

end KLOS.Neron

end
