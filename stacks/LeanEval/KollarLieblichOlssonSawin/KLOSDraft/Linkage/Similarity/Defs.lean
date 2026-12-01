module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.DivisorDefs
public import StacksFrontier.AlgebraicGeometry.AmpleTransport.Basic
public import StacksFrontier.AlgebraicGeometry.Ample.Defs
public import StacksFrontier.AlgebraicGeometry.AmplePowers.Basic
public import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClass
public import StacksFrontier.AlgebraicGeometry.ProjInclusionDegreeSection.Unit
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.IntegralDivisorGeneration
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection

set_option maxSynthPendingDepth 3

/-!
# Definitions for cluster L-sim (book 8.3, 8.5)

* Topological predicates `AmpleCrit` (8.5.15 (i)–(iii)) and `SimCrit` (8.5.17 (5)); they only use
  the topology of the scheme, hence transport along homeomorphisms.
* Sections and zero sets (Layer A): `tpow Y L m = L^{⊗ m}`, sections `Γ(tpow Y L m, ⊤)`, zero set
  `zeroSetOf M s = (nonvanishingLocus M s)ᶜ`, restriction `resSec f M s` to a pullback, units
  `Γ(Y,⊤)ˣ` acting on sections.
* `Sigma Y` (8.3.2).
* `IsGeneric`: "a Zariski-dense open subset of the k-points of a finite product of spaces of
  sections" (a set containing the non-vanishing locus of a nonzero polynomial in the coordinates).
* `DetectsLinSim Z x` (8.5.8).
* `ImCl`: the image of `Cl(S) → Pic(C)` for a curve `C` mapping to the regular locus `V ⊂ S`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS

/-! ### Topological predicates -/

section Topological

variable (X : Scheme.{u})

/-- A closed subset of pure codimension one without embedded structure: a finite union of closures
of codimension-one points (the book's "divisor `D ⊂ X`", reduced). -/
def IsDivSet (D : Set X) : Prop :=
  ∃ S : Set (CodimOne X), S.Finite ∧ D = ⋃ x ∈ S, closure {x.1}

/-- Book 8.5.15 (i)–(iii), a purely topological predicate on a codimension-one point `x` (the
prime divisor `H = closure {x}`): for every divisor `D ⊂ X` and distinct closed points
`p, q ∉ D` there is a divisor `H(p,q)` with `H ∩ D = H(p,q) ∩ D`, `p ∉ H(p,q)`, `q ∈ H(p,q)`. -/
def AmpleCrit (x : CodimOne X) : Prop :=
  ∀ D : Set X, IsDivSet X D → ∀ p q : X, IsClosed ({p} : Set X) → IsClosed ({q} : Set X) →
    p ≠ q → p ∉ D → q ∉ D →
    ∃ H' : Set X, IsDivSet X H' ∧ closure {x.1} ∩ D = H' ∩ D ∧ p ∉ H' ∧ q ∈ H'

/-- Book 8.5.17 (5), a purely topological predicate on a pair of codimension-one points: for any
two disjoint closed irreducible subsets `Z₁, Z₂` of dimension `≥ 1` there is a prime divisor
`H'` satisfying the (topological) ample-`ℚ`-Cartier criterion with
`H' ∩ Zᵢ = Hᵢ ∩ Zᵢ`. -/
def SimCrit (x₁ x₂ : CodimOne X) : Prop :=
  ∀ Z₁ Z₂ : Set X, IsClosed Z₁ → IsClosed Z₂ → IsIrreducible Z₁ → IsIrreducible Z₂ →
    Disjoint Z₁ Z₂ → 1 ≤ topologicalKrullDim Z₁ → 1 ≤ topologicalKrullDim Z₂ →
    ∃ y : CodimOne X, AmpleCrit X y ∧ closure {y.1} ∩ Z₁ = closure {x₁.1} ∩ Z₁ ∧
      closure {y.1} ∩ Z₂ = closure {x₂.1} ∩ Z₂

end Topological

/-! ### Detecting linear similarity (book 8.5.8) -/

section Detect

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- A closed subset `Z ⊂ X` *detects linear similarity to the prime divisor `D_x`* if every
effective (finitely supported) divisor `D'` with `Supp D' ∩ Z = D_x ∩ Z` is linearly similar to
`D_x`. -/
def DetectsLinSim (Z : Set X) (x : CodimOne X) : Prop :=
  ∀ D' : Div X, 0 ≤ D' → D'.IsFin → Div.supp D' ∩ Z = closure {x.1} ∩ Z →
    LinSimilar D' (primeDiv x)

end Detect

/-! ### Sections of line bundles and zero sets (Layer A) -/

section Sections

variable (Y : Scheme.{u}) (L : Y.Modules)
  [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]

/-- The tensor power `L^{⊗ m}` of an invertible sheaf. -/
def tpow (m : ℕ) : Y.Modules :=
  Stacks.SheafOfModules.Invertible.tensorPower Y.toRingedSpace.presheaf
    (structureSheafRing Y.toRingedSpace).property L (m : ℤ)

variable {Y}

/-- The zero set of a global section `s` of a module `M`: the complement of its nonvanishing
locus (the support of the zero scheme `Z(s)`). -/
def zeroSetOf (M : Y.Modules) (s : Γ(M, ⊤)) : Set Y := (Stacks.Ample.nonvanishingLocus M s)ᶜ

/-- Restriction of a global section of `M` to a global section of the pullback `f^* M`. -/
def resSec {W : Scheme.{u}} (f : W ⟶ Y) (M : Y.Modules) (s : Γ(M, ⊤)) :
    Γ((Scheme.Modules.pullback f).obj M, ⊤) :=
  Stacks.AlgebraicGeometry.PullbackUnit.pullbackSection f M s

/-- Two global sections of a module differ by a unit of `Γ(Y, 𝒪_Y)`. -/
def AssocSec (M : Y.Modules) (s t : Γ(M, ⊤)) : Prop :=
  ∃ u : Γ(Y, ⊤)ˣ, t = (u : Γ(Y, ⊤)) • s

/-- The set `Γ_B(Y, L, m)` of sections of `L^m` with zero set exactly `B` (book 8.3.6). -/
def GammaEq (L : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (B : Set Y) (m : ℕ) : Set Γ(tpow Y L m, ⊤) :=
  {s | zeroSetOf (tpow Y L m) s = B}

/-- The set `Γ_{⊂B}(Y, L, m)` of sections of `L^m` with zero set contained in `B`. -/
def GammaSub (L : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (B : Set Y) (m : ℕ) : Set Γ(tpow Y L m, ⊤) :=
  {s | zeroSetOf (tpow Y L m) s ⊆ B}

end Sections

/-! ### `Σ(Y)` (book 8.3.2) -/

section SigmaDef

/-- The `S₂` inequality `min(2, dim 𝒪_{Y,y}) ≤ depth 𝒪_{Y,y}` at the point `y` itself. -/
def DepthOK (Y : Scheme.{u}) (y : Y) : Prop :=
  (min 2 (ringKrullDim (Y.presheaf.stalk y)) : WithBot ℕ∞) ≤
    ((Module.depth (Y.presheaf.stalk y) (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
      (Y.presheaf.stalk y) : ℕ∞) : WithBot ℕ∞)

/-- `Σ(Y)` (book 8.3.2): the points `y` of a reduced noetherian scheme whose local ring has
dimension `0`, or has dimension `1` and is not regular, or is not `S₂` (read pointwise: the
inequality `DepthOK` fails at `y`, i.e. `y` is an associated point of a Cartier divisor of the
non-regular locus; this is the reading under which `Σ(Y)` is finite, 8.3.3). -/
def Sigma (Y : Scheme.{u}) : Set Y :=
  {y | ringKrullDim (Y.presheaf.stalk y) = 0 ∨
    (ringKrullDim (Y.presheaf.stalk y) = 1 ∧ ¬ IsRegularLocalRing (Y.presheaf.stalk y)) ∨
    ¬ DepthOK Y y}

/-- `y` is a minimal point (generic point of an irreducible component) of the set `S`. -/
def IsMinPt {Y : Scheme.{u}} (S : Set Y) (y : Y) : Prop :=
  y ∈ S ∧ ∀ z ∈ S, z ⤳ y → z = y

end SigmaDef

/-! ### Genericity -/

section Generic

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- The `k`-algebra structure on `Γ(X, 𝒪_X)` induced by `X ⟶ Spec k`, as a ring hom. -/
def algebraMapΓ (f : X ⟶ Spec (.of k)) : k →+* Γ(X, ⊤) :=
  f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom

/-- The `k`-vector space structure on the global sections of a module over `X ⟶ Spec k`. -/
@[instance_reducible]
def kModule (f : X ⟶ Spec (.of k)) (M : X.Modules) : Module k Γ(M, ⊤) :=
  Module.compHom _ (algebraMapΓ f)

/-- A set `S` of tuples of global sections `(sᵢ) ∈ ∏ Γ(Mᵢ, ⊤)` is *generic* if it contains the
non-vanishing locus of a nonzero polynomial in the coordinates with respect to some bases
(in particular the spaces `Γ(Mᵢ, ⊤)` are finite dimensional over `k`). For `k` infinite such a set
is Zariski dense (and open). -/
def IsGeneric (f : X ⟶ Spec (.of k)) {ι : Type} [Finite ι] (M : ι → X.Modules)
    (S : Set (∀ i, Γ(M i, ⊤))) : Prop :=
  ∃ (n : ι → ℕ) (b : ∀ i, letI := kModule f (M i); Module.Basis (Fin (n i)) k Γ(M i, ⊤))
    (P : MvPolynomial (Σ i, Fin (n i)) k), P ≠ 0 ∧
    ∀ s : ∀ i, Γ(M i, ⊤),
      MvPolynomial.eval (fun ij : Σ i, Fin (n i) =>
        letI := kModule f (M ij.1); (b ij.1).repr (s ij.1) ij.2) P ≠ 0 → s ∈ S

/-- The common zero set `⋂ᵢ Z(sᵢ)` of a tuple of sections: the (set-theoretic) complete
intersection. -/
def ciSet {ι : Type} (M : ι → X.Modules) (s : ∀ i, Γ(M i, ⊤)) : Set X :=
  ⋂ i, zeroSetOf (M i) (s i)

end Generic

/-! ### Image of `Cl(S) → Pic(C)` -/

section ClPic

variable {C S : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]

/-- For a normal scheme `S` with regular locus `V` (so `Cl(S) ≅ Cl(V) = Pic(V)`) and a morphism
`jC : C ⟶ V` from a regular curve, the image of `Cl(S) → Pic(C) ⊂ Cl(C)`. -/
def ImCl (V : S.Opens) (jC : C ⟶ V.toScheme) : Set (weilDivisorClassGroup C) :=
  Set.range fun x : V.toScheme.picardGroup =>
    picardToWeilDivisorClassGroup C (Stacks.SheafOfModules.pullbackPicardHom jC x)

/-- The class of the point divisor `[c]` of a codimension-one point `c` of `C`. -/
def ptClass (c : CodimOne C) : weilDivisorClassGroup C :=
  (((codimOneEquivPrimeDivisor C c).toWeilDivisor : WeilDivisor C) : weilDivisorClassGroup C)

/-- The ideal in the local ring `𝒪_{S,p}` of a prime divisor `B` (a codimension-one point with
`p ∈ closure {B}`): the preimage of the maximal ideal of `𝒪_{S,B}` under the generization map. -/
def divisorIdealAt {S : Scheme.{u}} (p : S) (B : S) (h : B ⤳ p) :
    Ideal (S.presheaf.stalk p) :=
  Ideal.comap (S.presheaf.stalkSpecializes h).hom (IsLocalRing.maximalIdeal (S.presheaf.stalk B))

/-- The ideal in `𝒪_{S,p}` of a closed subscheme `ι : C ⟶ S` at a point `p' ∈ C` over `p`: the
kernel of `ι^♯ : 𝒪_{S,p} → 𝒪_{C,p'}`. -/
def subschemeIdealAt {S C : Scheme.{u}} (ι : C ⟶ S) (p' : C) :
    Ideal (S.presheaf.stalk (ι p')) :=
  RingHom.ker (ι.stalkMap p').hom

/-- The local intersection multiplicity `i_p(B, C) = length 𝒪_{S,p}/(I_B + I_C)` of a prime
divisor `B` and a closed subscheme `ι : C ⟶ S` at the point `p' ∈ C` (book 8.4.7). -/
def locIntersectionMult {S C : Scheme.{u}} (ι : C ⟶ S) (p' : C) (B : S) (h : B ⤳ ι p') : ℕ∞ :=
  Module.length (S.presheaf.stalk (ι p'))
    (S.presheaf.stalk (ι p') ⧸ (divisorIdealAt (ι p') B h ⊔ subschemeIdealAt ι p'))

open Classical in
/-- `i_{p'}(B, C)` with value `0` if `p'` does not lie on `B`. -/
def intersMult {S C : Scheme.{u}} (ι : C ⟶ S) (p' : C) (B : S) : ℕ∞ :=
  if h : B ⤳ ι p' then locIntersectionMult ι p' B h else 0

section Pencil

variable {S : Scheme.{u}} {K : Type u} [Field K]

/-- The member `s₀ + u s₁` of the pencil. -/
def pencilSec (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) (u : K) (gS : S ⟶ Spec (.of K)) : Γ(L, ⊤) :=
  s₀ + (algebraMapΓ gS u) • s₁

/-- The member `C_u` of the pencil, as a closed subscheme of `S`. -/
abbrev pencilMember (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) (u : K) (gS : S ⟶ Spec (.of K)) : Scheme.{u} :=
  (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subscheme

open scoped Stacks.ModuleStalk in
/-- The zero set `M_g = Z(g(s₀, -s₁))` of the binary form `g(X, Y)` evaluated at the pencil
sections (a section of `L^{⊗ deg g}`), described stalkwise: at `x`, choose a generator `e` of the
rank-one stalk `L_x`, write `s₀ = a e`, `s₁ = b e`, and ask `g(a, -b) ∈ 𝔪_x` (independent of `e` for
homogeneous `g`).  For the linear form `g = X - u Y` this is the zero set of `pencilSec u`; in general
it is the member of the pencil over the closed point of `𝔸¹_K` (or `∞`) cut out by `g`. -/
def pencilFormZero (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) (gS : S ⟶ Spec (.of K))
    (g : MvPolynomial (Fin 2) K) : Set S :=
  {x | ∃ e : L.presheaf.stalk x, (∀ m, ∃ a : S.presheaf.stalk x, m = a • e) ∧
    ∃ a b : S.presheaf.stalk x, (L.presheaf.Γgerm x).hom s₀ = a • e ∧
      (L.presheaf.Γgerm x).hom s₁ = b • e ∧
      MvPolynomial.eval₂ ((S.presheaf.Γgerm x).hom.comp (algebraMapΓ gS)) ![a, -b] g ∈
        IsLocalRing.maximalIdeal (S.presheaf.stalk x)}

end Pencil

end ClPic

end KLOS

end
