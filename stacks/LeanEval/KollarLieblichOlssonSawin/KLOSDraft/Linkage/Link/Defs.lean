module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.DivisorDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianDef

set_option maxSynthPendingDepth 3

/-!
# Linkage, residue fields and transversality: definitions (book 8.7.1, 8.7.4, 8.8.1)

All *topological* predicates of this cluster are defined for a scheme `X` using only the topological
space `|X|`, the specialization order (through `CodimOne X`) and a relation `sa` on
codimension-one points, which stands for `~sa` (`LinSimilarAmple (primeDiv x) (primeDiv y)`) and is
an *input*: cluster L-sim proves that a homeomorphism preserves it.  `sa x x` means that the prime
divisor `[closure {x}]` is an ample `ℚ`-Cartier divisor.  Throughout `n = dim X` and `r` is the
admissible parameter of ch8.md §0.2 (`r = 2`, or `r = 1` over Hilbertian fields).

Scheme-theoretic companions: `redSub Z` (reduced closed subscheme on `closure Z`), `interSch Z W`
(scheme-theoretic intersection of the two reduced subschemes), `ResidueIso`, `ResidueEmbeds`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS

namespace Link

variable {X Y : Scheme.{u}}

/-! ### Scheme-theoretic objects -/

/-- The reduced closed subscheme of `X` supported on `closure Z`. -/
def redIdeal (Z : Set X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure Z, isClosed_closure⟩

/-- The reduced closed subscheme on `closure Z`. -/
def redSub (Z : Set X) : Scheme.{u} := (redIdeal Z).subscheme

/-- The closed immersion `redSub Z ⟶ X`. -/
def redSubι (Z : Set X) : redSub Z ⟶ X := (redIdeal Z).subschemeι

/-- The scheme-theoretic intersection of the reduced subschemes on `Z` and `W`. -/
def interSch (Z W : Set X) : Scheme.{u} := Limits.pullback (redSubι Z) (redSubι W)

/-- `k[T] := Γ(T, 𝒪_T)` as a `k`-algebra, for `T` a scheme over `Spec k`. -/
@[instance_reducible]
def gammaAlg {k : Type u} [Field k] {T : Scheme.{u}} (g : T ⟶ Spec (.of k)) : Algebra k Γ(T, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra

/-- The `k`-algebra structure on the residue field `κ(x)` of a point of `X ⟶ Spec k`. -/
@[instance_reducible]
def residueAlg {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (x : X) :
    Algebra k (X.residueField x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra

/-- The nonsingular locus `X^ns`: points whose local ring is regular (in characteristic `0` this
is the smooth locus over `k`). -/
def nonsingularLocus (X : Scheme.{u}) : Set X := {x | IsRegularLocalRing (X.presheaf.stalk x)}

/-- There is a `k`-embedding `κ(p) ↪ κ(q)`. -/
def ResidueEmbeds {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (p q : X) : Prop :=
  letI := residueAlg f p
  letI := residueAlg f q
  Nonempty (X.residueField p →ₐ[k] X.residueField q)

/-- The reduced `0`-dimensional subschemes on the finite sets of closed points `Z₁, Z₂` are
isomorphic over `k`: there is a bijection of points inducing `k`-isomorphisms of residue fields. -/
def ResidueIso {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (Z₁ Z₂ : Set X) : Prop :=
  ∃ β : Z₁ ≃ Z₂, ∀ x : Z₁,
    letI := residueAlg f x.1
    letI := residueAlg f (β x).1
    Nonempty (X.residueField x.1 ≃ₐ[k] X.residueField (β x).1)

/-! ### Topological predicates -/

section Top

variable (sa : CodimOne X → CodimOne X → Prop)

/-- The prime divisor `[closure {x}]` as a subset. -/
def PD (x : CodimOne X) : Set X := closure {x.1}

/-- (Book 8.7.1.) `H_Z, H_W` are *linked on `Z ∪ W`* if some prime divisor `H ~sa H_Z` has the same
trace as `H_Z` on `Z` and the same trace as `H_W` on `W`. -/
def IsLinked (Z W : Set X) (HZ HW : CodimOne X) : Prop :=
  ∃ H : CodimOne X, sa H HZ ∧ PD H ∩ Z = PD HZ ∩ Z ∧ PD H ∩ W = PD HW ∩ W

/-- (Book 8.7.4.) *Linking is free on `Z ∪ W`* (for the class of the ample prime divisor `H0`):
for some finite set `S` of closed points, any two prime divisors `~sa H0` avoiding `S` are linked. -/
def FreeLinking (H0 : CodimOne X) (Z W : Set X) : Prop :=
  ∃ S : Set X, S.Finite ∧ (∀ s ∈ S, IsClosed {s}) ∧ ∀ HZ HW : CodimOne X, sa HZ H0 → sa HW H0 →
    Disjoint (PD HZ) S → Disjoint (PD HW) S → IsLinked sa Z W HZ HW

/-- `W` is an `L`-isci of dimension `r` in a space of dimension `n`: an irreducible closed set of
dimension `r` which is the intersection of `n - r` prime divisors `~sa H0` (ch8.md §0.2). -/
def IsLisci (n r : ℕ) (H0 : CodimOne X) (W : Set X) : Prop :=
  IsClosed W ∧ IsIrreducible W ∧ topologicalKrullDim W = r ∧
    ∃ H : Fin (n - r) → CodimOne X, (∀ i, sa (H i) H0) ∧ W = ⋂ i, PD (H i)

/-- (Book 8.7.10(2).) The topological condition for `κ(p) ↪ κ(q)`: there are an irreducible curve
`Z ∋ q` and an `L`-isci `W` of dimension `r` with `Z ∩ W = {p}` such that linking is free on
`Z ∪ W` (for some ample prime divisor `H0`). -/
def EmbedPred (n r : ℕ) (p q : X) : Prop :=
  ∃ H0 : CodimOne X, sa H0 H0 ∧ ∃ Z W : Set X, IsClosed Z ∧ IsIrreducible Z ∧
    topologicalKrullDim Z = 1 ∧ IsLisci sa n r H0 W ∧ Z ∩ W = {p} ∧ q ∈ Z ∧
    FreeLinking sa H0 Z W

/-- (Book 8.8.9 query 4, ch8.md 8.7.11.) `Z₁, Z₂` are "isomorphic" topologically: a bijection
`β` with `EmbedPred x (β x)` and `EmbedPred (β x) x` for all `x ∈ Z₁`. -/
def Q4 (n r : ℕ) (Z₁ Z₂ : Set X) : Prop :=
  ∃ β : Z₁ ≃ Z₂, ∀ x : Z₁, EmbedPred sa n r x.1 (β x).1 ∧ EmbedPred sa n r (β x).1 x.1

/-- (Book 8.8.1, modified, ch8.md §2.7.) *Linking on `W₂` determines linking on `W₁`* (relative to
`Z`, for the class of `H0`). -/
def LinkingDetermines (H0 : CodimOne X) (Z W₁ W₂ : Set X) : Prop :=
  ∃ S : Set X, S.Finite ∧ (∀ s ∈ S, IsClosed {s}) ∧ ∀ HZ HW : CodimOne X, sa HZ H0 → sa HW H0 →
    Disjoint (PD HZ) S → Disjoint (PD HW) S → IsIrreducible (W₂ ∩ PD HW) →
    IsLinked sa Z W₂ HZ HW → IsLinked sa Z W₁ HZ HW

/-- *Linking is minimally restrictive on `W₁` relative to `Z`*: linking on every `L`-isci `W₂` of
dimension `r` with the same intersection set `Z ∩ W₂ = Z ∩ W₁` determines linking on `W₁`. -/
def MinRestrictive (n r : ℕ) (H0 : CodimOne X) (Z W₁ : Set X) : Prop :=
  ∀ W₂ : Set X, IsLisci sa n r H0 W₂ → Z ∩ W₂ = Z ∩ W₁ → LinkingDetermines sa H0 Z W₁ W₂

/-- (Book 8.8.5, Query 3.) `C ∩ H` is transversal: linking is minimally restrictive on `H`
relative to `C` (for the class of `H`, which is ample). -/
def Q3 (n r : ℕ) (C : Set X) (H : CodimOne X) : Prop :=
  MinRestrictive sa n r H C (PD H)

end Top

/-! ### Hypotheses and the true relation `~sa` -/

/-- The true relation `~sa` on codimension-one points: both prime divisors are ample `ℚ`-Cartier
and linearly similar (book 8.1.1). -/
def saOf (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] :
    CodimOne X → CodimOne X → Prop :=
  fun x y => LinSimilarAmple (primeDiv x) (primeDiv y)

/-- The standing hypothesis `H_r` of ch8.md §0.2: `X/k` is a normal projective geometrically
irreducible variety in characteristic `0` (`NPVar`) of dimension `n`, `r` is admissible
(`r = 2`, or `r = 1` and `k` Hilbertian) and `n > 1 + r`. -/
structure Hr (X : Scheme.{u}) (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) (n r : ℕ) : Prop where
  np : NPVar X k f
  dim : topologicalKrullDim X = n
  adm : r = 2 ∨ (r = 1 ∧ IsHilbertian k)
  lt : r + 1 < n

/-- Topological condition for `p` to be a `k`-rational point (book 8.7.8(2)): `Z` an `L`-isci
curve, `W` an `L`-isci of dimension `r`, `Z ∩ W = {p}` and free linking. -/
def KPointPred (sa : CodimOne X → CodimOne X → Prop) (n r : ℕ) (p : X) : Prop :=
  ∃ H0 : CodimOne X, sa H0 H0 ∧ ∃ Z W : Set X, IsLisci sa n 1 H0 Z ∧ IsLisci sa n r H0 W ∧
    Z ∩ W = {p} ∧ FreeLinking sa H0 Z W

/-- `κ(p) = k`. -/
def IsKPoint {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (p : X) : Prop :=
  letI := residueAlg f p
  Function.Surjective (algebraMap k (X.residueField p))

/-- (Book 8.7.5(2).) `k[Z∩W]^× / (k[Z]^× · k[W]^×)` is torsion. -/
def UnitsTorsionQuot (Z W : Set X) : Prop :=
  ∀ u : Γ(interSch Z W, ⊤)ˣ, ∃ n : ℕ, 0 < n ∧ u ^ n ∈
    (Units.map (Limits.pullback.fst (redSubι Z) (redSubι W)).appTop.hom.toMonoidHom).range ⊔
    (Units.map (Limits.pullback.snd (redSubι Z) (redSubι W)).appTop.hom.toMonoidHom).range

/-- (Book 8.7.5(3)(a), characteristic `0`.) `Z ∩ W` is reduced and `k[Z∩W] = k[Z]` or
`k[Z∩W] = k[W]`. -/
def CondThree (Z W : Set X) : Prop :=
  IsReduced (interSch Z W) ∧
    (Function.Bijective (Limits.pullback.fst (redSubι Z) (redSubι W)).appTop.hom ∨
     Function.Bijective (Limits.pullback.snd (redSubι Z) (redSubι W)).appTop.hom)

/-- `Z₁ ⊆ Z₂` as closed subschemes of `X` (the immersion of `Z₁` factors through `Z₂`). -/
def SchemeLE {S₁ S₂ : Scheme.{u}} (ι₁ : S₁ ⟶ X) (ι₂ : S₂ ⟶ X) : Prop :=
  ∃ g : S₁ ⟶ S₂, g ≫ ι₂ = ι₁

end Link

end KLOS

end
