module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Interfaces
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianDef
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.DivisorClass

set_option maxSynthPendingDepth 3

/-!
# Definitions for the numerical-equivalence cluster L-num (book 8.9)

* `HasDivClass L D`: the invertible sheaf `L` has the divisor class `[D]` in `Cl(X)`
  (sheaf-free divisors `D : Div X` are linked to sheaves only through `Cl(X)`).
* `IsRegPt`, `IsHIsci d H a`: regular points; `closure {a}` is an irreducible curve which is a
  set-theoretic intersection of `d` ample prime divisors `~sa H` (an "`H`-isci", book 8.9.6).
* `IsReducedInter a h`: the scheme-theoretic intersection of the integral closed subschemes with
  generic points `a`, `h` is reduced.
* `KIsoPts f Z₁ Z₂`: finite sets of closed points whose reduced `k`-schemes are isomorphic
  (a bijection with `k`-isomorphisms of residue fields).
* `AmpleDegEq k f d D₁ D₂`: numerical equivalence of the prime divisors `D₁, D₂` as seen by all
  ample invertible sheaves (`(L^d · D₁) = (L^d · D₂)`).
* `HPFamily f H`: the family of algebraic t-pencils whose general member is `~sa H` (book 6.4.7).
* `Admissible r k l`: `r = 2`, or `r = 1` with both fields Hilbertian.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}}

/-- `r` is admissible for the pair of base fields (book-notes/ch8.md §0.2, replacing `BH(k)`). -/
def Admissible (r : ℕ) (k l : Type u) [Field k] [Field l] : Prop :=
  r = 2 ∨ (r = 1 ∧ IsHilbertian k ∧ IsHilbertian l)

/-- Regular points. -/
def IsRegPt (x : X) : Prop := IsRegularLocalRing (X.presheaf.stalk x)

section DivClass

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- The invertible sheaf `L` has class `[D]` in the divisor class group `Cl(X)`
(`D` must be a finitely-supported-locally Weil divisor, i.e. an element of `WeilDivisor X`). -/
def HasDivClass (L : X.Modules)
    [h : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (D : Div X) : Prop :=
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := h
  ∃ W : WeilDivisor X, (∀ y : CodimOne X, W.1 (codimOneEquivPrimeDivisor X y) = D y) ∧
    weilDivisorClassOfInvertibleSheaf X L = (W : weilDivisorClassGroup X)

end DivClass

/-- `closure {a}` is a curve that is the set-theoretic intersection of `d` ample prime divisors,
each `~sa H` (book 8.9.6: "`H`-isci curve"; topologically meaningful by T-8.1.2). -/
def IsHIsci (d : ℕ) (H : CodimOne X) [IsIntegral X] [IsLocallyNoetherian X] (a : X) : Prop :=
  height a = 1 ∧ ∃ s : Fin d → CodimOne X,
    (∀ i, LinSimilarAmple (primeDiv (s i)) (primeDiv H)) ∧ closure {a} = ⋂ i, closure {(s i).1}

/-- The scheme-theoretic intersection of the integral closed subschemes with generic points
`a`, `h` is reduced. -/
def IsReducedInter (a h : X) : Prop :=
  IsReduced (Limits.pullback (Stacks.Chow.integralComponentAt a).subschemeι
    (Stacks.Chow.integralComponentAt h).subschemeι)

section Residue

variable {k : Type u} [Field k]

/-- The `k`-algebra structure on the residue field `κ(x)` induced by `f : X ⟶ Spec k`. -/
@[instance_reducible]
def residueAlgebra (f : X ⟶ Spec (.of k)) (x : X) : Algebra k (X.residueField x) :=
  (((X.evaluation ⊤ x trivial).hom.comp (f.appTop.hom.comp
    (Scheme.ΓSpecIso (.of k)).inv.hom))).toAlgebra

/-- Two sets of points are isomorphic as reduced `k`-schemes (when finite sets of closed points):
a bijection together with `k`-algebra isomorphisms of the residue fields. -/
def KIsoPts (f : X ⟶ Spec (.of k)) (Z₁ Z₂ : Set X) : Prop :=
  ∃ β : Z₁ ≃ Z₂, ∀ z : Z₁,
    letI := residueAlgebra f z.1
    letI := residueAlgebra f (β z).1
    Nonempty (X.residueField z.1 ≃ₐ[k] X.residueField (β z).1)

end Residue

section Degree

variable [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
  [IsProper f] (d : ℕ)

/-- Numerical equivalence of the prime divisors `D₁, D₂` as seen by all ample invertible
sheaves: `(L^d · D₁) = (L^d · D₂)` for every ample `L`. -/
def AmpleDegEq (D₁ D₂ : CodimOne X) : Prop :=
  ∀ (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L],
    Scheme.Modules.IsAmple X L → degree k f d L D₁ = degree k f d L D₂

/-- `(H^d · D₁) = (H^d · D₂)` for the divisor `H` (computed with any invertible `L` of class
`[mH]`, `m ≥ 1`). -/
def DegEqAt (H D₁ D₂ : CodimOne X) : Prop :=
  ∀ (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (m : ℕ),
    1 ≤ m → HasDivClass L (m • primeDiv H) → degree k f d L D₁ = degree k f d L D₂

end Degree

section Pencils

variable [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]

/-- Book 6.4.7: algebraic t-pencils whose members, with finitely many exceptions, are the
irreducible ample divisors `y` with `y ~sa H`. -/
def HPFamily (f : X ⟶ Spec (.of k)) (H : CodimOne X) : Set (Set (Set (CodimOne X))) :=
  {𝒟 | IsAlgTPencil f 𝒟 ∧ ∃ F : Set (Set (CodimOne X)), F.Finite ∧
    ∀ D ∈ 𝒟, D ∉ F → ∃ y : CodimOne X, D = {y} ∧ LinSimilarAmple (primeDiv y) (primeDiv H)}

end Pencils

end KLOS

end
