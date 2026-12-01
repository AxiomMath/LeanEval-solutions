module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Interfaces
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Dimension

set_option maxSynthPendingDepth 3

/-!
# Topological + degree predicates for cluster P-lin (book 6.5.1, 6.5.7)

Everything here is defined from the topology of `X`, a predicate `Alg` on families of reduced
divisors (to be instantiated by `IsAlgTPencil f`, "algebraic t-pencil"), and an integer weight
`w : CodimOne X → ℤ` on prime divisors (to be instantiated by `degree k f d L`). This is what makes
the transport `LinTop_map_iff` formal.

* `setDeg w D = ∑_{y ∈ D} w y`: the degree of the reduced divisor with components `D`.
* `pencilGenmin w 𝒟`: `genmin {deg D_λ}` over the members of `𝒟` (book 6.4.9).
* `IsGenMinMember w 𝒟 D`: `D ∈ 𝒟` is a generically minimal member (book 6.5.1).
* `LinTop Alg w A₁ A₂`: the predicate `P(A₁, A₂)` of book 6.5.7 (with the repairs of
  `book-notes/ch6.md` §6.5.7*).
* `IsGeomIntegralDiv f y`: the prime divisor `closure {y}` is geometrically integral over `k`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}}

/-- Degree of the reduced divisor with components `D` for the weight `w`. -/
def setDeg (w : CodimOne X → ℤ) (D : Set (CodimOne X)) : ℤ := ∑ᶠ y ∈ D, w y

/-- `genmin {deg D_λ : D_λ ∈ 𝒟}` (book 6.4.9, 6.5.1). -/
def pencilGenmin (w : CodimOne X → ℤ) (𝒟 : Set (Set (CodimOne X))) : EReal :=
  genmin (fun D : 𝒟 => ((setDeg w D : ℤ) : ℝ))

/-- `D` is a generically minimal member of `𝒟` (book 6.5.1): `deg D = genmin_λ deg D_λ`. -/
def IsGenMinMember (w : CodimOne X → ℤ) (𝒟 : Set (Set (CodimOne X))) (D : Set (CodimOne X)) :
    Prop :=
  D ∈ 𝒟 ∧ (((setDeg w D : ℤ) : ℝ) : EReal) = pencilGenmin w 𝒟

/-- `Λ_gmin`: the generically minimal members. -/
def gminMembers (w : CodimOne X → ℤ) (𝒟 : Set (Set (CodimOne X))) : Set (Set (CodimOne X)) :=
  {D | IsGenMinMember w 𝒟 D}

/-- **The predicate `P(A₁, A₂)` of book 6.5.7**, topological given `Alg` and `w`: there is a closed
`W` of codimension `≥ 2` such that for every algebraic t-pencil `𝒟` with base locus `B ⊄ W`, in
general position for the components of `A₁ + A₂`, there is a cofinite `Λ* ⊆ Λ_gmin` such that for
all `D₁ ≠ D₂` in `Λ*` the reduced divisors `A₁ + D₁`, `A₂ + D₂` are generically minimal members of
some algebraic t-pencil `𝒢`. (`A₁ ∪ D₁` is the set of components of `A₁ + D₁`.) -/
def LinTop (Alg : Set (Set (CodimOne X)) → Prop) (w : CodimOne X → ℤ)
    (A₁ A₂ : Set (CodimOne X)) : Prop :=
  ∃ W : Set X, IsCodimTwo W ∧
    ∀ (𝒟 : Set (Set (CodimOne X))) (B : Set X), Alg 𝒟 → IsTPencilWith 𝒟 B →
      (∀ y ∈ A₁ ∪ A₂, InGeneralPosition 𝒟 B y.1) → ¬ B ⊆ W →
      ∃ Λ : Set (Set (CodimOne X)), Λ ⊆ gminMembers w 𝒟 ∧ (gminMembers w 𝒟 \ Λ).Finite ∧
        ∀ D₁ ∈ Λ, ∀ D₂ ∈ Λ, D₁ ≠ D₂ →
          ∃ 𝒢 : Set (Set (CodimOne X)), Alg 𝒢 ∧ IsGenMinMember w 𝒢 (A₁ ∪ D₁) ∧
            IsGenMinMember w 𝒢 (A₂ ∪ D₂)

/-- The prime divisor `closure {y}` is geometrically integral over `k` (book: "geometrically
irreducible component", `book-notes/ch6.md` 6.5.7*/6.5.9*; in char 0, integral + geometrically
irreducible = geometrically integral). -/
def IsGeomIntegralDiv {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (y : CodimOne X) : Prop :=
  GeometricallyIntegral ((primeDivisorOf y).idealSheaf.subschemeι ≫ f)

/-- The reduced divisors `Div.ofSet S₁`, `Div.ofSet S₂` are *generating pairs* for `~`: finite,
without common component, linearly equivalent, each with a geometrically integral component
(book 6.5.9*). -/
def IsGenPair {k : Type u} [Field k] [IsIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k)) (S₁ S₂ : Set (CodimOne X)) : Prop :=
  S₁.Finite ∧ S₂.Finite ∧ Disjoint S₁ S₂ ∧ LinEquiv X (Div.ofSet S₁) (Div.ofSet S₂) ∧
    (∃ y ∈ S₁, IsGeomIntegralDiv f y) ∧ (∃ y ∈ S₂, IsGeomIntegralDiv f y)

end KLOS

end
