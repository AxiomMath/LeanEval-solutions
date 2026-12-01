module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.Facts

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Definitions for the pencil step of 8.5.12 (`pencil_infinite_aux`)

* `GoodSurf f xs ι` / `CIWit` / `GoodCI`: a general complete-intersection surface `S = ⋂ Z(s'_j)`
  (as an integral closed subscheme `ι : Zs ⟶ X`, reduced, equal to the scheme-theoretic complete
  intersection, `X` Cohen-Macaulay along it) satisfying everything `ci_generic_good` gives, plus
  `NPVar` (geometric integrality) -- see `Pencil.Ci`.
* `PencilGood L s₀ s₁ c`: the pencil `s₀ + u s₁` of sections of an invertible sheaf `L` on a surface
  `S` has the properties produced by the book's choice of the pencil (D₀ + Σ D_x, general `τ`;
  gaps G5/G6 of the blueprint), in the form consumed by `KLOS.relations_of_base_points`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

section Surf

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X]
  {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X) [IsClosedImmersion ι]

/-- The surface `ι : Zs ⟶ X` is normal projective geometrically integral of dimension `2`
(`NPVar`), Lefschetz-good (`LefschetzGoodAux`), and meets each `D_x`, `x ∈ xs`, in the irreducible
curve `closure {w}`, `w` a codimension-one point of `Zs`. -/
structure GoodSurf (xs : Finset (CodimOne X)) : Prop where
  lef : LefschetzGoodAux ι
  npvar : NPVar Zs k (ι ≫ f)
  dim2 : topologicalKrullDim Zs = 2
  curve : ∀ x ∈ xs, ∃ w : CodimOne Zs, ι '' closure {w.1} = closure {x.1} ∩ Set.range ι

variable (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
  {c : ℕ} (m' : Fin c → ℕ) (s' : ∀ j, Γ(tpow X A (m' j), ⊤))

/-- The ideal sheaf of the scheme-theoretic complete intersection `Z(s'_1, …, s'_c)`. -/
def ciIdeal : X.IdealSheafData :=
  ⨆ j : Fin c, Stacks.Divisors.zeroScheme X (tpow X A (m' j)) (s' j)

/-- `ι : Zs ⟶ X` is a *good model* of the complete intersection `Z(s')`: it is the reduced
(`ι.ker = ciIdeal`) scheme-theoretic complete intersection, `X` is Cohen-Macaulay along it (so
`s'` is a regular sequence at its points and Koszul applies), and `GoodSurf`. -/
structure CIWit (xs : Finset (CodimOne X)) : Prop extends GoodSurf f ι xs where
  range_eq : Set.range ι = ciSet (fun j : Fin c => tpow X A (m' j)) s'
  ker_eq : ι.ker = ciIdeal A m' s'
  cm : ∀ z : Zs, IsCohenMacaulayLocalRing (X.presheaf.stalk (ι z))

end Surf

section GoodCIdef

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X] (A : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] {c : ℕ}
  (xs : Finset (CodimOne X)) (m' : Fin c → ℕ) (s' : ∀ j, Γ(tpow X A (m' j), ⊤))

/-- `s'` has a good model. -/
def GoodCI : Prop :=
  ∃ (Zs : Scheme.{u}) (_ : IsIntegral Zs) (_ : IsLocallyNoetherian Zs) (ι : Zs ⟶ X)
    (_ : IsClosedImmersion ι), CIWit f ι A m' s' xs

end GoodCIdef

section PencilDef

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] {K : Type u} [Field K]
  (gS : S ⟶ Spec (.of K)) {W : Type u}
  (L : S.Modules) [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  (s₀ s₁ : Γ(L, ⊤)) (c : Option W → CodimOne S)

/-- **The pencil `s₀ + u s₁` of the book's 8.5.12 on a surface `S`** (with the repairs G5, G6 of the
blueprint).  `c none = D₀` and `c (some x) = D_x` are the components of the special member
`Z(s₀) = D₀ ∪ ⋃ D_x`; every `u ≠ 0` member is irreducible (so the only reducible member is the
special one); the base locus `Z(s₀) ∩ Z(s₁)` is a finite set of closed points of the regular locus
`V`; each component has a *private* base point (lying on no other component of `Z(s₀)`; G5); all
but finitely many members are smooth integral curves inside `V` (G6) and there is an irreducible
member `closure {b}` with `u₁ ≠ 0` (the extra component of `J` in `relations_of_base_points`). -/
structure PencilData where
  c_inj : Function.Injective c
  zero_eq : zeroSetOf L s₀ = ⋃ i, closure {(c i).1}
  r : ℕ
  p : Fin r → S
  p_inj : Function.Injective p
  p_closed : ∀ i, IsClosed ({p i} : Set S)
  base_eq : zeroSetOf L s₀ ∩ zeroSetOf L s₁ = Set.range p
  private_pt : ∀ i, ∃ q : Fin r, p q ∈ closure {(c i).1} ∧ ∀ i' ≠ i, p q ∉ closure {(c i').1}
  V : S.Opens
  hV : (V : Set S) = {x | IsRegularLocalRing (S.presheaf.stalk x)}
  G : Set K
  G_cofinite : Gᶜ.Finite
  zero_notMem : (0 : K) ∉ G
  hG : ∀ u ∈ G, IsIntegral (KLOS.pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (KLOS.pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1
        ((Stacks.Chow.zeroSchemeOfSection S L (KLOS.pencilSec L s₀ s₁ u gS)).subschemeι ≫ gS) ∧
      Set.range (Stacks.Chow.zeroSchemeOfSection S L (KLOS.pencilSec L s₀ s₁ u gS)).subschemeι ⊆ V
  irr : ∀ u : K, u ≠ 0 → IsIrreducible (zeroSetOf L (KLOS.pencilSec L s₀ s₁ u gS))
  /-- finitely many extra prime divisors: the components of the reducible members over the "bad"
  closed points of `ℙ¹_K` (the discriminant), each contained in a member `M_g`.  The book's form of
  the hypothesis `hBcomp` of `relations_of_base_points`. -/
  badDiv : Finset (CodimOne S)
  badDiv_sub : ∀ y ∈ badDiv, ∃ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree ∧
    Irreducible g ∧ closure {y.1} ⊆ KLOS.pencilFormZero L s₀ s₁ gS g
  /-- every reducible member `M_g` (`g` an irreducible binary form not associated to `X₀`, the
  special member) has all its components in `badDiv`; equivalently all but finitely many members
  over closed points of `ℙ¹_K` are irreducible (Bertini over `K̄`, Galois descent). -/
  bad_comp : ∀ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree → Irreducible g →
    ¬ Associated g (MvPolynomial.X 0) → ¬ IsIrreducible (KLOS.pencilFormZero L s₀ s₁ gS g) →
    ∀ y : CodimOne S, IsMinPt (KLOS.pencilFormZero L s₀ s₁ gS g) y.1 → y ∈ badDiv
  b : CodimOne S
  u₁ : K
  u₁_ne : u₁ ≠ 0
  b_eq : closure {b.1} = zeroSetOf L (KLOS.pencilSec L s₀ s₁ u₁ gS)

end PencilDef

section SurfPencil

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X]
  {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X) [IsClosedImmersion ι]
  (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]

/-- The restriction `ι^* A^{m₁}` of `A^{m₁}` to the surface. -/
abbrev resMod (m₁ : ℕ) : Zs.Modules := (Scheme.Modules.pullback ι).obj (tpow X A m₁)

instance resMod_isInvertible (m₁ : ℕ) :
    SheafOfModules.IsInvertible Zs.presheaf Zs.ringCatSheaf.2 (resMod ι A m₁) :=
  inferInstance

/-- **The pencil on the surface**: there is a section `σ'` of `ι^* A^{m₁}` and a generic set `G'`
of sections `τ'` such that for every `τ' ∈ G'` the pencil `(σ', τ')` has all the properties of
`PencilData`, for components `D₀` (some codimension-one point `d₀`) and `D_x = closure {wx x}`
(the curves `D_x ∩ S`, `ι '' closure {wx x} = closure {x} ∩ S`). -/
def SurfacePencil (xs : Finset (CodimOne X)) (m₁ : ℕ) : Prop :=
  ∃ σ' : Γ(resMod ι A m₁, ⊤), ∃ G' : Set (∀ _ : Fin 1, Γ(resMod ι A m₁, ⊤)),
    IsGeneric (ι ≫ f) (fun _ : Fin 1 => resMod ι A m₁) G' ∧
    ∀ τ' ∈ G', ∀ wx : xs → CodimOne Zs,
      (∀ x, ι '' closure {(wx x).1} = closure {x.1.1} ∩ Set.range ι) →
      ∃ d₀ : CodimOne Zs,
        Nonempty (PencilData (ι ≫ f) (resMod ι A m₁) σ' (τ' 0)
          (fun i : Option xs => i.elim d₀ wx))

end SurfPencil

end KLOS.Lsim.Dense

end
