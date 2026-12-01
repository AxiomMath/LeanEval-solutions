module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# NS-c: the data `CrossTermData` (cohomology groups of the rank-one sheaf with Frobenius)

Split off from `CrossTerm.lean` so that the geometric construction (`CrossTermSheaf.lean`) can
produce it.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.NoStableLine

open scoped Classical in
/-- Extension by zero of a function on a subgroup to the ambient group. -/
def extendByZero {G : Type*} [Group G] {M : Type*} [Zero M] (H : Subgroup G) (θ : H → M) : G → M :=
  fun g => if h : g ∈ H then θ ⟨g, h⟩ else 0

/-- Cohomological input for `crossTerm_asymptotic`: the compactly supported cohomology groups
`H^0_c, H^1_c, H^2_c` of the rank-one sheaf on `U_{𝔽_{p^m}}` attached to `θ`, with the geometric
Frobenius `φ_i` (of `𝔽_{p^m}`), such that the point sums over `U(𝔽_{p^{mk}})` are the alternating
traces of `φ_i ^ k`, with the Weil-II weight bounds (`H^0_c`: `≤ 1`, `H^1_c`: `≤ p^{m/2}`) and
`H^2_c` (coinvariants) of dimension `≤ 1` with Frobenius eigenvalue of absolute value `p^m`. -/
structure CrossTermData (m : ℕ) (p : ℕ) (E : Type) [Field E] (ι' : E →+* ℂ) (S : ℕ → ℂ) where
  (V0 V1 V2 : Type)
  [a0 : AddCommGroup V0] [a1 : AddCommGroup V1] [a2 : AddCommGroup V2]
  [m0 : Module E V0] [m1 : Module E V1] [m2 : Module E V2]
  [f0 : FiniteDimensional E V0] [f1 : FiniteDimensional E V1] [f2 : FiniteDimensional E V2]
  (φ0 : Module.End E V0) (φ1 : Module.End E V1) (φ2 : Module.End E V2)
  (trace_formula : ∀ k : ℕ, 1 ≤ k → S (m * k) =
    ι' (LinearMap.trace E V0 (φ0 ^ k)) - ι' (LinearMap.trace E V1 (φ1 ^ k)) +
      ι' (LinearMap.trace E V2 (φ2 ^ k)))
  (root0 : ∀ z, (φ0.charpoly.map ι').IsRoot z → ‖z‖ ≤ 1)
  (root1 : ∀ z, (φ1.charpoly.map ι').IsRoot z → ‖z‖ ≤ Real.sqrt p ^ m)
  (finrank2 : Module.finrank E V2 ≤ 1)
  (root2 : ∀ z, (φ2.charpoly.map ι').IsRoot z → ‖z‖ = (p : ℝ) ^ m)

attribute [instance] CrossTermData.a0 CrossTermData.a1 CrossTermData.a2 CrossTermData.m0
  CrossTermData.m1 CrossTermData.m2 CrossTermData.f0 CrossTermData.f1 CrossTermData.f2

/-- Field-generic version of `frobSum`: the point sum over `U(𝔽_{#k^n})` for `f : U ⟶ Spec k`. -/
def frobSumK {k : Type} [Field k] [Finite k] {U : Scheme.{0}} [ConnectedSpace U]
    (f : U ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : GeometricPoint U)
    {R : Type*} [NonAssocSemiring R] (Φ : EtaleFundamentalGroup U x → R) (n : ℕ) : R :=
  ∑ᶠ (y : closedPoints U) (_ : residueDegree f y.1 ∣ n),
    (residueDegree f y.1 : R) * Φ (geometricFrobeniusFamily f x y ^ (n / residueDegree f y.1))

end DirichletWeylBound.CharSum.NoStableLine
