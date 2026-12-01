module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.DivisorDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.ChangeOfBasis
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFamilyDivisors
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts

set_option maxSynthPendingDepth 3

/-!
# Definitions for the Picard cluster (Lefschetz for `Cl`, Hodge index, non-Cartier centres)

* `IsGenericSet U`: `U ⊆ V` (a finite-dimensional `k`-vector space) contains the non-vanishing
  locus of a nonzero polynomial function on `V`, i.e. a nonempty Zariski-open subset of the affine
  space `V` (its `k`-points).
* `IsBasepointFree V`: a linear system `V ⊆ Γ(X, L)` without base points.
* `restrictDiv ι D`: the restriction `D|_Z` to a closed integral subscheme `ι : Z ⟶ X` of a Weil
  divisor `D` not containing the generic point of `Z`, as a divisor on the codimension-one
  points of `Z` (`ord_w` of the restriction of a local equation of `D` at `ι w`).
* `IsNumTrivial k f L`: an invertible sheaf with `deg (L|_C) = 0` on every integral curve.
* `nonCartierLocus`, `IsNonCartierCentre`, `IsNonQCartierCentre` (book 10.3.19).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS

/-! ### Generic subsets of a vector space -/

section Generic

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- `U` contains the non-vanishing locus of a nonzero polynomial function on the
finite-dimensional space `V` (computed in some, equivalently any, basis). If `k` is infinite
this is a Zariski-dense `k`-subset of `V` containing a nonempty open. -/
def IsGenericSet (U : Set V) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) k V) (P : MvPolynomial (Fin n) k), P ≠ 0 ∧
    ∀ v : V, MvPolynomial.eval (fun i => b.repr v i) P ≠ 0 → v ∈ U

/-- Over an infinite field a generic set is nonempty. -/
theorem IsGenericSet.nonempty [Infinite k] {U : Set V} (hU : IsGenericSet (k := k) U) :
    U.Nonempty := by
  obtain ⟨n, b, P, hP, hU⟩ := hU
  have : ∃ x : Fin n → k, MvPolynomial.eval x P ≠ 0 := by
    by_contra h
    push_neg at h
    exact hP (MvPolynomial.funext fun x => by simpa using h x)
  obtain ⟨x, hx⟩ := this
  refine ⟨b.equivFun.symm x, hU _ ?_⟩
  have h : (fun i => b.repr (b.equivFun.symm x) i) = x := by
    have := b.equivFun.apply_symm_apply x
    rw [Module.Basis.equivFun_apply] at this
    exact funext fun i => congrFun this i
  rwa [h]

/-- `U` meets the nonvanishing locus of every nonzero polynomial on `V` (Zariski density; the weak
form of `IsGenericSet`, which asks for a nonempty open). Ji's Lefschetz theorem (`Picard/Ji`)
only produces such dense sets. -/
def IsDenseSet (U : Set V) : Prop :=
  ∀ (n : ℕ) (b : Module.Basis (Fin n) k V) (P : MvPolynomial (Fin n) k), P ≠ 0 →
    ∃ v ∈ U, MvPolynomial.eval (fun i => b.repr v i) P ≠ 0

theorem IsDenseSet.mono {U W : Set V} (h : IsDenseSet (k := k) U) (hUW : U ⊆ W) :
    IsDenseSet (k := k) W := fun n b P hP => by
  obtain ⟨v, hv, h⟩ := h n b P hP
  exact ⟨v, hUW hv, h⟩

/-- A dense set in a finite-dimensional space is nonempty (take `P = 1`). -/
theorem IsDenseSet.nonempty [FiniteDimensional k V] {U : Set V} (h : IsDenseSet (k := k) U) :
    U.Nonempty := by
  obtain ⟨v, hv, -⟩ := h _ (Module.finBasis k V) 1 one_ne_zero
  exact ⟨v, hv⟩

/-- A generic set meets every dense set in a dense set. -/
theorem IsGenericSet.isDenseSet_inter {U W : Set V} (hU : IsGenericSet (k := k) U)
    (hW : IsDenseSet (k := k) W) : IsDenseSet (k := k) (U ∩ W) := by
  intro m b' Q hQ
  obtain ⟨n, b, P, hP, hU⟩ := hU
  obtain ⟨P', hP', hPP'⟩ := KLOS.Lsim.exists_poly_of_basis b' b P hP
  obtain ⟨v, hvW, hv⟩ := hW m b' (P' * Q) (mul_ne_zero hP' hQ)
  rw [MvPolynomial.eval_mul] at hv
  have h1 : MvPolynomial.eval (fun i => b'.repr v i) P' ≠ 0 := left_ne_zero_of_mul hv
  have h2 : MvPolynomial.eval (fun i => b'.repr v i) Q ≠ 0 := right_ne_zero_of_mul hv
  refine ⟨v, ⟨hU v ?_, hvW⟩, h2⟩
  exact fun h0 => h1 ((hPP' v).trans h0)

end Generic

/-! ### Linear systems -/

section LinearSystems

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (L : X.Modules)
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

/-- The linear system `V ⊆ Γ(X, L)` has no base point: every point of `X` is outside the zero
scheme of some member. -/
def IsBasepointFree (V : Submodule k (Stacks.Bertini.globalSections k f L)) : Prop :=
  ∀ x : X, ∃ s ∈ V, x ∉ (Stacks.Divisors.zeroScheme X L (s : Γ(L, ⊤))).support

/-- The zero scheme `Z(s) ⊆ X` of a global section of an invertible sheaf, as a scheme. -/
abbrev zeroLocus (s : Stacks.Bertini.globalSections k f L) : Scheme.{u} :=
  (Stacks.Divisors.zeroScheme X L (s : Γ(L, ⊤))).subscheme

end LinearSystems

/-- The two spellings of invertibility (via `X.presheaf` and via `X.sheaf.obj`) agree. -/
instance isInvertible_sheaf_of_presheaf {X : Scheme.{u}} (L : X.Modules)
    [h : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := h

/-- Pull-backs of invertible sheaves are invertible. -/
instance isInvertible_pullback' {X Y : Scheme.{u}} (π : Y ⟶ X) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 ((Scheme.Modules.pullback π).obj L) :=
  Stacks.Chow.GenuineChern.isInvertible_pullback π L

/-! ### Restriction of Weil divisors to a closed integral subscheme -/

section Restrict

variable {X Z : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Z]
  [IsLocallyNoetherian Z] (ι : Z ⟶ X) [IsClosedImmersion ι]

/-- The inclusion of the stalk at `x` into the function field. -/
def stalkToFunctionField (x : X) : X.presheaf.stalk x →+* X.functionField :=
  (X.presheaf.stalkSpecializes (genericPoint_specializes x)).hom

/-- **Restriction `D|_Z`** of a Weil divisor `D` of `X` to the codimension-one points of `Z`,
assuming `D` does not contain the generic point `ξ = ι(η_Z)`: if `D` has a local equation `g`
(a unit of `𝒪_{X,ξ}` with `ord_y g = D(y)` for all `y` generalizing `ι w`), then
`(D|_Z)(w) = ord_w (g|_Z)`, where `g|_Z ∈ K(Z)` is the image of `g` under
`𝒪_{X,ξ} → 𝒪_{Z,η_Z} = K(Z)`. This is independent of `g` up to units, and is `0` (junk) if no
such `g` exists. -/
def restrictDiv (D : Div X) : Div Z := fun w =>
  if h : ∃ g : X.presheaf.stalk (ι (genericPoint Z)), IsUnit g ∧
      ∀ y : CodimOne X, ι w.1 ∈ closure {y.1} → X.ord (stalkToFunctionField _ g) y.1 = D y then
    Z.ord (ι.stalkMap (genericPoint Z) h.choose : Z.functionField) w.1
  else 0

/-- **The conclusion of the Lefschetz theorem for class groups** (book 10.2.5) for the closed
immersion `ι : Z ⟶ X` of an integral subscheme, in the form used in book 8.5.9/8.5.10:
`Z` is a normal subscheme of dimension `dim X - 1` such that every Weil divisor `D` of `X`
(finitely supported) not containing the generic point of `Z`

* is Cartier at (the image of) every codimension-one point of `Z` (`Z ∩ Sing X` has
  codimension `≥ 2` in `Z`), so that `D|_Z` is a well-defined divisor of `Z`, and
* if `D|_Z` is principal on `Z` (i.e. `D` is trivial in `Cl(Z)`), then `D` is torsion in `Cl(X)`.

(So `Cl(X) → Cl(Z)` has torsion kernel on classes represented by divisors missing `ξ`; since
`Pic(Z ∖ Sing X) ↪ Cl(Z)` this is also the statement about `Cl(X) → Pic(Z ∖ Sing X)`.) -/
def LefschetzGoodAux : Prop :=
  IsNormalScheme Z ∧
    ∀ D : Div X, D.IsFin → ι (genericPoint Z) ∉ D.supp →
      (∀ w : CodimOne Z, IsCartierAt D (ι w.1)) ∧
      (IsPrincipal Z (restrictDiv ι D) → ∃ m : ℕ, 0 < m ∧ IsPrincipal X (m • D))

end Restrict

/-- `ι : Z ⟶ X` is a closed immersion of an integral (locally noetherian) scheme satisfying
`LefschetzGoodAux`. -/
def LefschetzGood {X Z : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (ι : Z ⟶ X)
    [IsClosedImmersion ι] : Prop :=
  ∃ (_ : IsIntegral Z) (_ : IsLocallyNoetherian Z), LefschetzGoodAux ι

/-! ### Numerical triviality -/

section Numerical

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- An invertible sheaf is numerically trivial: it has degree `0` on every integral curve. -/
def IsNumTrivial (f : X ⟶ Spec (.of k)) [IsProper f] (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] : Prop :=
  ∀ z : X, height z = 1 → cycleDegree k f L z = 0

end Numerical

/-! ### Non-Cartier centres (book 10.3.19) -/

section NonCartier

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- `x` is a generic point of an irreducible component of `S`: it is maximal for
generization in `S`. -/
def IsGenericPointOfComponent (S : Set X) (x : X) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, y ⤳ x → x ⤳ y

/-- The non-Cartier locus of `D`: points at which `D` is not Cartier. -/
def nonCartierLocus (D : Div X) : Set X := {x | ¬ IsCartierAt D x}

/-- The non-`ℚ`-Cartier locus of `D`: points at which no positive multiple of `D` is Cartier. -/
def nonQCartierLocus (D : Div X) : Set X := {x | ∀ m : ℕ, 0 < m → ¬ IsCartierAt (m • D) x}

/-- Book 10.3.19: `x` is a non-Cartier centre if it is the generic point of a component of the
non-Cartier locus of some (finitely supported) Weil divisor. -/
def IsNonCartierCentre (x : X) : Prop :=
  ∃ D : Div X, D.IsFin ∧ IsGenericPointOfComponent (nonCartierLocus D) x

/-- Book 10.3.19: `x` is a non-`ℚ`-Cartier centre if it is the generic point of a component of
the non-`ℚ`-Cartier locus of some (finitely supported) Weil divisor. -/
def IsNonQCartierCentre (x : X) : Prop :=
  ∃ D : Div X, D.IsFin ∧ IsGenericPointOfComponent (nonQCartierLocus D) x

end NonCartier

end KLOS

end
