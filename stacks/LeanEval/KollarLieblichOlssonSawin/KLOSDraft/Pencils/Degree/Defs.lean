module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Interfaces

set_option maxSynthPendingDepth 3

/-!
# Definitions for the degree cluster P-deg (book §6.2, §6.4)

* `fibreMult F y`, `fibreDiv F y`: the fibre divisor of the algebraic pencil with function field `F`
  over the place of `F` below the vertical prime divisor `y` (`Σ e_{y'} [y']`, `e_{y'}` the least
  positive value of `ord_{y'}` on `F`).
* `HasFibres f 𝒟 Q`: `𝒟 = algTPencil F` for a *non-composite* (`F` algebraically closed in `K(X)`)
  subfield of transcendence degree one all of whose fibre divisors satisfy `Q`.
  `IsQCartierPencil f 𝒟` (fibres `ℚ`-Cartier), `HP f H` (book 6.4.7: `ℚ`-Cartier fibres linearly
  similar to `H`).
* `interComps D z`: generic points of the irreducible components of `closure {z} ∩ tSupp D`.
* `liftDeg 𝒟 g z`: `genmin_{D ∈ 𝒟} Σ_{w ∈ interComps D z} g w` (book 6.4.11, one induction step).
* `IsSelection P E σ`: `σ Z ∈ P` is a t-pencil in general position for `Z` and with base locus
  missing `E` in codimension `≥ 2`; `pDeg σ N r z`: the topological degree function `deg_P`
  of book 6.4.11, normalised to be `1` on `N r`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}}

section Fibres

variable [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k] [Algebra k X.functionField]

/-- `e_{y'}`: least positive value of `ord_{y'}` on `F` (`0` if `y'` is not vertical). -/
def fibreMult (F : IntermediateField k X.functionField) (y : CodimOne X) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ∃ g ∈ F, g ≠ 0 ∧ X.ord g y.1 = n}

/-- The fibre divisor of `F` over the place of `F` below the vertical prime divisor `y`. -/
def fibreDiv (F : IntermediateField k X.functionField) (y : CodimOne X) : Div X :=
  fun y' => if IsVertical F y' ∧ pencilRing F y'.1 = pencilRing F y.1 then (fibreMult F y' : ℤ)
    else 0

end Fibres

section Pencils

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- `𝒟 = algTPencil F` with `F` of transcendence degree one, algebraically closed in `K(X)`, and
every fibre divisor of `F` satisfying `Q`. -/
def HasFibres {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (𝒟 : Set (Set (CodimOne X)))
    (Q : Div X → Prop) : Prop :=
  letI := functionFieldAlgebra f
  ∃ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 ∧
    (∀ a : X.functionField, IsAlgebraic F a → a ∈ F) ∧ 𝒟 = algTPencil F ∧
    ∀ y, IsVertical F y → Q (fibreDiv F y)

/-- Non-composite algebraic t-pencil with `ℚ`-Cartier fibres. -/
def IsQCartierPencil {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (𝒟 : Set (Set (CodimOne X))) :
    Prop :=
  HasFibres f 𝒟 IsQCartier

/-- Non-composite algebraic t-pencil all but finitely many of whose vertical prime divisors lie in
a `ℚ`-Cartier fibre.  This is what the degree cluster actually needs (a good fibre can always be
chosen, and the exceptional sets of the "for almost all `D`" statements absorb the bad ones). -/
def IsQCartierPencilCof {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (𝒟 : Set (Set (CodimOne X))) : Prop :=
  letI := functionFieldAlgebra f
  ∃ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 ∧
    (∀ a : X.functionField, IsAlgebraic F a → a ∈ F) ∧ 𝒟 = algTPencil F ∧
    {y | IsVertical F y ∧ ¬ IsQCartier (fibreDiv F y)}.Finite

theorem IsQCartierPencil.cof {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    {𝒟 : Set (Set (CodimOne X))} (h : IsQCartierPencil f 𝒟) : IsQCartierPencilCof f 𝒟 := by
  obtain ⟨F, h1, h2, h3, h4⟩ := h
  exact ⟨F, h1, h2, h3, (Set.finite_empty).subset fun y hy => hy.2 (h4 y hy.1)⟩

/-- Book 6.4.7: the set `HP` of non-composite algebraic t-pencils whose fibres are `ℚ`-Cartier and
linearly similar to `H`. -/
def HP {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (H : Div X) : Set (Set (Set (CodimOne X))) :=
  {𝒟 | HasFibres f 𝒟 fun Δ => IsQCartier Δ ∧ LinSimilar Δ H}

end Pencils

section Lift

/-- Generic points of the irreducible components of `closure {z} ∩ tSupp D`. -/
def interComps (D : Set (CodimOne X)) (z : X) : Set X :=
  {w | Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ closure ({z} : Set X) ∩ tSupp D)
    (closure ({w} : Set X))}

/-- One step of book 6.4.11: `genmin_{D ∈ 𝒟} Σ_{w ∈ Z ∩ D} g w`, for `Z = closure {z}`. -/
def liftDeg (𝒟 : Set (Set (CodimOne X))) (g : X → ℝ) (z : X) : ℝ :=
  (genmin fun D : 𝒟 => ∑ᶠ w ∈ interComps D.1 z, g w).toReal

/-- A selection of pencils from `P`: for each finite `Z` a member of `P` whose base locus makes it
a t-pencil in general position for `Z`, and whose base locus avoids (in codim `≥ 2`) every point
of `E`. -/
def IsSelection (P : Set (Set (Set (CodimOne X)))) (E : Finset X)
    (σ : Finset X → Set (Set (CodimOne X))) : Prop :=
  ∀ Z : Finset X, σ Z ∈ P ∧ ∃ B, IsTPencilWith (σ Z) B ∧
    ∀ z ∈ Z ∪ E, InGeneralPosition (σ Z) B z

/-- The topological degree function `deg_P` of book 6.4.11, on points `z` of height `r`,
normalised by `deg_P (N r) = 1`; `σ` selects the pencil used for each pair `{z, N r}`. -/
def pDeg (σ : Finset X → Set (Set (CodimOne X))) (N : ℕ → X) : ℕ → X → ℝ
  | 0, _ => 0
  | 1, z => ((tDeg (σ {z, N 1}) z).toNat : ℝ) / ((tDeg (σ {z, N 1}) (N 1)).toNat : ℝ)
  | r + 2, z => liftDeg (σ {z, N (r + 2)}) (pDeg σ N (r + 1)) z /
      liftDeg (σ {z, N (r + 2)}) (pDeg σ N (r + 1)) (N (r + 2))

end Lift

end KLOS

end
