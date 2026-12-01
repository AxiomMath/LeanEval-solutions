module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs

set_option maxSynthPendingDepth 3

/-!
# Vocabulary on algebraic pencils for cluster P-lin (book 6.1.12, 6.1.13, 6.5.1, 6.5.3-6.5.5)

For a subfield `k ⊂ F ⊂ K(X)` of transcendence degree one (the function field of the parameter
curve `C` of a pencil `π : X ⇢ C`), with `pencilRing F y = F ∩ 𝒪_{X,y}` (see `Pencils/Defs.lean`):

* `IsNonComposite F`: `F` is algebraically closed in `K(X)` (book 6.1.10 (4)).
* `IsKRational F y`: the place of `F` below the vertical divisor `y` has residue field `k`,
  i.e. `y` lies over a `k`-point of `C`.
* `IsGenReduced F y`: `y` is generically reduced in its fibre (ramification index `1` over `C`):
  some `π ∈ F` has `ord_y π = 1`.
* `IsTrueMember F S` (book 6.5.1): `S` is the set of all components `y'` of a fibre `D_c`,
  `c ∈ C(k)`, with `D_c` generically reduced; i.e. `S = red(D_c)`.
* `IsLinearPencil F`: `C ≅ ℙ¹`, i.e. `F = k(t)` (book: "linear pencil").
* `IsRationalPencil F`: `C` has genus `0`, i.e. `C` is a smooth conic
  `a x² + b y² = 1` (`char k ≠ 2`): `F = k(x, y)`.
* `HasSmoothBasePoint F`: a closed point of the base locus at which `X` is regular (= smooth,
  `char 0`) — hypothesis of the rationality test 6.1.12.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k] [Algebra k X.functionField]

/-- `F` is algebraically closed in `K(X)`: the pencil `π : X ⇢ C` is not composite. -/
def IsNonComposite (F : IntermediateField k X.functionField) : Prop :=
  ∀ a : X.functionField, IsAlgebraic F a → a ∈ F

/-- The vertical divisor `y` lies over a `k`-rational point of the parameter curve: the residue
field of `F ∩ 𝒪_{X,y}` is `k`. -/
def IsKRational (F : IntermediateField k X.functionField) (y : CodimOne X) : Prop :=
  ∀ r ∈ pencilRing F y.1, ∃ a : k,
    ¬ ∃ u ∈ pencilRing F y.1, (r - algebraMap k X.functionField a) * u = 1

variable [IsLocallyNoetherian X]

/-- `y` is generically reduced in its fibre: `ord_y π = 1` for some `π ∈ F`. -/
def IsGenReduced (F : IntermediateField k X.functionField) (y : CodimOne X) : Prop :=
  ∃ π ∈ F, π ≠ 0 ∧ X.ord π y.1 = 1

/-- Book 6.5.1: `S` is a *true member*, `S = red(D_c)` for a `k`-point `c` with `D_c` generically
reduced: `S` is the set of all vertical divisors over one `k`-rational place, all generically
reduced. -/
def IsTrueMember (F : IntermediateField k X.functionField) (S : Set (CodimOne X)) : Prop :=
  ∃ y : CodimOne X, IsVertical F y ∧ IsKRational F y ∧
    S = {y' | IsVertical F y' ∧ pencilRing F y'.1 = pencilRing F y.1} ∧ ∀ y' ∈ S, IsGenReduced F y'

/-- Linear pencil: `C ≅ ℙ¹`, i.e. `F = k(t)` with `t` transcendental over `k`. -/
def IsLinearPencil (F : IntermediateField k X.functionField) : Prop :=
  ∃ t : X.functionField, Transcendental k t ∧ F = IntermediateField.adjoin k {t}

/-- Rational pencil: the parameter curve has genus `0`; in characteristic `0` such a curve is a
smooth conic `a x² + b y² = 1`, `a b ≠ 0`, with function field `k(x, y)`. -/
def IsRationalPencil (F : IntermediateField k X.functionField) : Prop :=
  ∃ (a b : k) (x y : X.functionField), a ≠ 0 ∧ b ≠ 0 ∧ Transcendental k x ∧
    algebraMap k _ a * x ^ 2 + algebraMap k _ b * y ^ 2 = 1 ∧
    F = IntermediateField.adjoin k {x, y}

/-- A closed point of the base locus of the pencil `F` at which `X` is regular. -/
def HasSmoothBasePoint (F : IntermediateField k X.functionField) : Prop :=
  ∃ x ∈ pencilBase F, IsClosed ({x} : Set X) ∧ IsRegularLocalRing (X.presheaf.stalk x)

end KLOS

end
