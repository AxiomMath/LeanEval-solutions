module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrWire

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf C of `surface_pencil_uniform`: all members `σ + uτ`, `u ≠ 0`, are irreducible

Let `R ⊂ ℙ(Γ(S, L))` be the locus of sections whose zero set is geometrically reducible
(`L = A^{m₁}|_S`, `m₁ ≫ 0`).  *Claim*: `codim R ≥ 2`.  (Counting: for `Z(s) = D₁ + D₂` with `D₁, D₂`
nonzero effective Weil divisors, `codim ≈ D₁·D₂ − (irregularity corrections) ≥ m₁·min(D·A)/2`
by Hodge index and Riemann–Roch; e.g. on `ℙ²` the reducible degree-`d` curves have codimension
`d − 1`, on `ℙ¹×ℙ¹` for class `(m,m)` they have codimension `≥ m`.  This is true only for `m₁`
large -- e.g. on `ℙ¹×ℙ¹` the class `(a,1)` has a *codimension-one* reducible locus -- and the
threshold is uniform in the family of general surfaces.)  Given the claim, the cone over the
projection of `R ∖ {[σ]}` from `[σ]` is a proper constructible set, whose `k`-points lie in the
zero set of a nonzero polynomial in `τ`; so for `τ` outside it, every line `σ + uτ`, `u ≠ 0`, misses
`R`.  Members that are `k`-reducible are geometrically reducible, so lie in `R`.  This holds for
every `σ` (also `σ = 0`: then it is the irreducibility of the general `Z(τ)`, Bertini II).
No composite pencils occur: a composite pencil through the point `[σ]` would give a whole line of
reducible members, i.e. a component of `R` of codimension `≤ N − 1`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]
  {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X) [IsClosedImmersion ι]
  (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]

/-- **Leaf C.** Reducible members form a locus of codimension `≥ 2`; a general pencil through
any `σ'` has no other reducible member, even over closed points of `ℙ¹_K`: the line `σ + uτ` misses `R`
over `k̄`, and a member `M_g` is irreducible since its geometric components are Galois conjugate
members `M_{u_j}` (the second clause of `IrrFacts`). -/
theorem surface_irr_members
(hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (hn3 : 3 ≤ n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : c + 2 = n) (xs : Finset (CodimOne X))
    : SurfUniform (c := c) f A xs (fun Zs _ _ ι _ m₁ => IrrQ (f := f) ι A xs m₁) :=
  SurfUniform.mono A (surface_reducible_codim hX n hn hn3 A hA c hc xs)
    (fun _ _ _ ι _ m₁ h => irrQ_of_reducibleCodim ι A hX xs m₁ h)

end KLOS.Lsim.Dense

end
