module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.DivisorDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Degree

set_option maxSynthPendingDepth 3

/-!
# Topological and algebraic pencils (book §6.1, §6.3, §6.4)

* `IsCodimTwo B`: `B` closed, all its points of coheight `≥ 2`.
* `tSupp S`: support `⋃_{y ∈ S} closure {y}` of a reduced divisor given by its components.
* `IsTPencilWith 𝒟 B` / `IsTPencil 𝒟`: book Def. 6.3.1 (purely topological). A member is a
  finite nonempty set of codimension-one points (the components of a reduced divisor).
* `algTPencil F`: for a subfield `k ⊂ F ⊂ K(X)` of transcendence degree one (an algebraic pencil
  `X ⇢ C`, `F = k(C)`, book 6.1.7), the t-pencil `|D|_t` of book Example 6.3.2, defined
  valuation-theoretically: a codimension-one point `y` is *vertical* if `F ⊄ 𝒪_{X,y}`; then
  `F ∩ 𝒪_{X,y}` is the local ring of the point of `C` under `y`; the closed fibre over that place
  is `{x | F ∩ 𝒪_{X,x} ⊆ F ∩ 𝒪_{X,y}}`; the base locus is the intersection of all closed fibres;
  members are the vertical prime divisors grouped by connected components of fibre minus base locus.
* `IsAlgTPencil f 𝒟`: `𝒟 = algTPencil F` for some such `F`.
* `tDeg 𝒟 c = max_λ #(closure {c} ∩ D_λ)` (book 6.4.2), `genmin` (book 6.4.9),
  `InGeneralPosition` (book 6.4.5).
* `cycleDegree k f L z = (L^{dim Z} · Z)` for `Z = closure {z}` (book 6.4.1, `deg_L`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}}

/-- A closed subset of codimension `≥ 2`. -/
def IsCodimTwo (B : Set X) : Prop := IsClosed B ∧ ∀ b ∈ B, 2 ≤ coheight b

/-- The support of the reduced divisor with components `S`. -/
def tSupp (S : Set (CodimOne X)) : Set X := ⋃ y ∈ S, closure {y.1}

/-- Book Def. 6.3.1: a topological pencil with base locus `B`. -/
structure IsTPencilWith (𝒟 : Set (Set (CodimOne X))) (B : Set X) : Prop where
  finite_nonempty : ∀ D ∈ 𝒟, D.Finite ∧ D.Nonempty
  cover : ∀ x : X, IsClosed ({x} : Set X) → ∃ D ∈ 𝒟, x ∈ tSupp D
  almost_irreducible : {D ∈ 𝒟 | ¬ D.Subsingleton}.Finite
  codimTwo : IsCodimTwo B
  inter_subset : ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, D ≠ D' → tSupp D ∩ tSupp D' ⊆ B
  inter_eq : ∃ F : Set (Set (CodimOne X)), F.Finite ∧
    ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, D ∉ F → D' ∉ F → D ≠ D' → tSupp D ∩ tSupp D' = B
  connected : ∀ D ∈ 𝒟, IsConnected (tSupp D \ B)

/-- A t-pencil (book 6.3.1). -/
def IsTPencil (𝒟 : Set (Set (CodimOne X))) : Prop := ∃ B, IsTPencilWith 𝒟 B

/-- `max_λ #(closure {c} ∩ D_λ)` over the members meeting the curve `closure {c}` in a finite set
(book 6.4.2, 6.2.6), for `c` the generic point of a curve. -/
def tDeg (𝒟 : Set (Set (CodimOne X))) (c : X) : ℕ∞ :=
  ⨆ D ∈ 𝒟, if (closure {c} ∩ tSupp D).Finite then (closure {c} ∩ tSupp D).encard else 0

/-- The generic minimum (book 6.4.9): `sup {c | {s | g s < c} finite}`. -/
def genmin {ι : Type*} (g : ι → ℝ) : EReal :=
  sSup {c : EReal | {i | (g i : EReal) < c}.Finite}

/-- Book 6.4.5: the t-pencil `𝒟` with base locus `B` is in general position for the closed
irreducible subset `closure {z}`: if `closure {z}` is positive-dimensional it lies in no member, and `closure {z} ∩ B` has
codimension `≥ 2` in `closure {z}`. -/
def InGeneralPosition (𝒟 : Set (Set (CodimOne X))) (B : Set X) (z : X) : Prop :=
  (1 ≤ height z → ∀ D ∈ 𝒟, z ∉ tSupp D) ∧
    ∀ b ∈ closure {z} ∩ B, ∃ w : X, z ⤳ w ∧ w ⤳ b ∧ w ≠ z ∧ w ≠ b

section Algebraic

variable [IsIntegral X] {k : Type u} [Field k] [Algebra k X.functionField]

/-- `F ∩ 𝒪_{X,x}` inside `K(X)`. -/
def pencilRing (F : IntermediateField k X.functionField) (x : X) : Subring X.functionField :=
  F.toSubalgebra.toSubring ⊓ (algebraMap (X.presheaf.stalk x) X.functionField).range

/-- A codimension-one point is vertical for `F` if `F ⊄ 𝒪_{X,y}` (it maps to a closed point of
the parameter curve). -/
def IsVertical (F : IntermediateField k X.functionField) (y : CodimOne X) : Prop :=
  pencilRing F y.1 ≠ F.toSubalgebra.toSubring

/-- The closed fibre through the vertical prime divisor `y` (it contains the base locus). -/
def pencilFibre (F : IntermediateField k X.functionField) (y : CodimOne X) : Set X :=
  {x | pencilRing F x ≤ pencilRing F y.1}

/-- The base locus: the intersection of all closed fibres. -/
def pencilBase (F : IntermediateField k X.functionField) : Set X :=
  ⋂ y ∈ {y : CodimOne X | IsVertical F y}, pencilFibre F y

/-- The t-pencil `|D|_t` of the algebraic pencil with function field `F` (book 6.3.2). -/
def algTPencil (F : IntermediateField k X.functionField) : Set (Set (CodimOne X)) :=
  {S | ∃ y : CodimOne X, IsVertical F y ∧
    S = {y' | IsVertical F y' ∧ pencilRing F y'.1 = pencilRing F y.1 ∧
      connectedComponentIn (pencilFibre F y \ pencilBase F) y'.1 =
        connectedComponentIn (pencilFibre F y \ pencilBase F) y.1}}

end Algebraic

/-- An algebraic t-pencil: `|D|_t` for an algebraic pencil (book 6.3.2); the `k`-structure of
`K(X)` comes from `f`. -/
def IsAlgTPencil [IsIntegral X] {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (𝒟 : Set (Set (CodimOne X))) : Prop :=
  letI := functionFieldAlgebra f
  ∃ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 ∧ 𝒟 = algTPencil F



/-- `deg_L(Z) = (L^{dim Z} · Z)` for `Z = closure {z}` with its reduced structure. -/
def cycleDegree (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) [IsProper f] (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (z : X) : ℤ :=
  if h : topologicalKrullDim (Stacks.Chow.integralComponentAt z).subscheme ≤ (height z).toNat then
    intersectionNumber k f (Stacks.Chow.integralComponentAt z).subschemeι (height z).toNat h
      (fun _ => L)
  else 0

end KLOS

end
