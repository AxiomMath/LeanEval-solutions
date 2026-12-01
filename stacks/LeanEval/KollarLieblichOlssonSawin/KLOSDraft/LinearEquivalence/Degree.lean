module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersection
public import StacksFrontier.AlgebraicGeometry.Chow.FirstChernClass.PrimeDivisor

set_option maxSynthPendingDepth 3

/-!
# Degrees of prime divisors with respect to an invertible sheaf

For `X` proper over `k` of dimension `n = d + 1`, an invertible sheaf `L` and a codimension-one
point `x`, `KLOS.degree k f d L x = (L^d · D_x)` is the Snapper intersection number (Stacks 0BEP)
of `d` copies of `L` on the prime divisor `D_x = closure {x}` with its reduced structure.
`KLOS.DegreeCompatible` says that a homeomorphism multiplies these degrees by a positive constant
(the book's "similar degree functions", 6.4.1 / 8.9.12).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

/-- The prime divisor (integral closed subscheme) with generic point a codimension-one point. -/
def primeDivisorOf {X : Scheme.{u}} (x : CodimOne X) : Stacks.Divisors.PrimeDivisor X :=
  Stacks.Divisors.PrimeDivisor.ofCoheightOne x.1 x.2

/-- `deg_L(D_x) = (L^d · D_x)`, where `d` should be `dim X - 1` (junk `0` if `dim D_x > d`). -/
def degree (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (d : ℕ)
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (x : CodimOne X) : ℤ :=
  if h : topologicalKrullDim (primeDivisorOf x).idealSheaf.subscheme ≤ d then
    intersectionNumber k f (primeDivisorOf x).idealSheaf.subschemeι d h (fun _ => L)
  else 0

/-- `φ` multiplies `L_X`-degrees of prime divisors by the positive constant `c`: the degree
functions `deg_{L_Y} ∘ φ` and `deg_{L_X}` are similar. -/
def DegreeCompatible {X Y : Scheme.{u}} {k l : Type u} [Field k] [Field l]
    (f : X ⟶ Spec (.of k)) [IsProper f] (g : Y ⟶ Spec (.of l)) [IsProper g] (d : ℕ)
    (φ : X ≃ₜ Y) (LX : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 LX]
    (LY : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 LY] : Prop :=
  ∃ c : ℚ, 0 < c ∧ ∀ x : CodimOne X,
    (degree l g d LY (codimOneEquiv φ x) : ℚ) = c * degree k f d LX x

end KLOS

end
