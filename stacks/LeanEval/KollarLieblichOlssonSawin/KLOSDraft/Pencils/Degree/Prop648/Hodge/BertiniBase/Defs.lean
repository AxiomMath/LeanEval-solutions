module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Curves

set_option maxSynthPendingDepth 3

/-!
# Definitions for `bertini_base_curve` (Bertini with a base curve)

* `fam3`, `KAlgClosedAt`: moved verbatim from `SurfaceReduction.lean`.
* `cutDivisor L t w`: the effective Cartier divisor cut on the integral subscheme `closure {w}`
  (reduced structure) by the section `t` of `L`.
* `CutChain L d s w`: a chain `w 0 = η, w 1, …, w (d-1)` of generic points of the partial zero loci
  `T_j = ⋂_{i<j} Z(s_i)`, each irreducible of dimension `d + 1 - j`, such that each cut
  `closure {w j} ∩ Z(s_j)` is generically reduced at `w (j+1)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.Hodge

attribute [local instance] Inv.isInvertible

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))

/-- `(H^{n-2} · P · Q)`: first `n-2` entries `H`, then `P`, then `Q`. -/
def fam3 (H P Q : Inv X) (n : ℕ) : Fin n → Inv X :=
  fun j => if j.val + 2 < n then H else if j.val + 2 = n then P else Q

/-- `k` is algebraically closed in the function field of the integral closed subscheme
`closure {y}`. -/
def KAlgClosedAt (y : X) : Prop :=
  haveI hI : IsIntegral (Stacks.Chow.integralComponentAt y).subscheme :=
    Stacks.Chow.isIntegral_integralComponentAt y
  haveI : IrreducibleSpace (Stacks.Chow.integralComponentAt y).subscheme := inferInstance
  letI := functionFieldAlgebra ((Stacks.Chow.integralComponentAt y).subschemeι ≫ f)
  ∀ a : (Stacks.Chow.integralComponentAt y).subscheme.functionField, IsAlgebraic k a →
    a ∈ Set.range (algebraMap k (Stacks.Chow.integralComponentAt y).subscheme.functionField)

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- The effective Cartier divisor cut on `closure {w}` (reduced structure) by the section `t` of
`L` (the ideal is the pullback of the zero scheme). -/
def cutDivisor (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (t : Γ(L, ⊤)) (w : X) :
    (Stacks.Chow.integralComponentAt w).subscheme.IdealSheafData :=
  (Stacks.Divisors.zeroScheme X L t).comap (Stacks.Chow.integralComponentAt w).subschemeι

/-- A chain of generic points of the partial zero loci of the sections `s_0, …, s_{d-2}` of `L`
on a variety of dimension `d + 1`; the cut `closure {w j} ∩ Z(s_j)` is generically reduced at
`w (j+1)` (the stalk of the cut divisor at a point over `w (j+1)` is a field). -/
structure CutChain (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (d : ℕ) (s : Fin (d - 1) → Γ(L, ⊤)) (w : ℕ → X) : Prop where
  gen : w 0 = genericPoint X
  height_eq : ∀ j, j ≤ d - 1 → height (w j) = ((d + 1 - j : ℕ) : ℕ∞)
  closure_eq : ∀ j, j ≤ d - 1 → closure {w j} = Tj s j
  field : ∀ (j : ℕ) (hj : j < d - 1),
    ∃ ξ : (cutDivisor L (s ⟨j, hj⟩) (w j)).subscheme,
      ((cutDivisor L (s ⟨j, hj⟩) (w j)).subschemeι ≫
          (Stacks.Chow.integralComponentAt (w j)).subschemeι) ξ = w (j + 1) ∧
        IsField ((cutDivisor L (s ⟨j, hj⟩) (w j)).subscheme.presheaf.stalk ξ)

end KLOS.P648.Hodge

end
