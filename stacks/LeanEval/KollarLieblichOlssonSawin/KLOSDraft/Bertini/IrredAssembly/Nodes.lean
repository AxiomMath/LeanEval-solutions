module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Nodes.CMAssemble
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Dim3.Main

set_option maxSynthPendingDepth 3

/-!
# Leaf nodes of the Bertini irreducibility assembly (book 10.1.14, 10.1.15)

The assembly in `KLOSDraft/Bertini/Irreducible.lean` is reduced to the following nodes:

* `isGeneral_irreducible_of_dense` (`SpreadOut.lean`): density of irreducible members implies
  openness (Stacks 055B constructibility + 0554/0559 black boxes).
* `bertini_irreducible_dim3` (below): the book's 10.1.14 for `dim V = 3` (projection to `ℙ²`,
  normalised graph, Stein factorisation, 10.1.13).
* `exists_component_model` (below): the components of `X_K` as integral `K`-varieties carrying the
  restricted linear system.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]

/-- **Book 10.1.14 for a three-dimensional system** (Stein factorisation of the normalised graph
of `X ⇢ ℙ²` and 10.1.13). -/
theorem bertini_irreducible_dim3 [CharZero k] [IsAlgClosed k] [IsIntegral X] [IsProper f]
    (V : LinSys f L) [FiniteDimensional k V] (hrank : Module.finrank k V = 3)
    (hV : IsMobile V) (hdim : ImageDimGE 2 V) :
    IsGeneral (k := k) (V := V) (fun s => IsIrreducible (locus s)) :=
  Dim3.bertini_irreducible_dim3_aux V hrank hV hdim

/-- **Components of the base change as varieties** (data for book 10.1.15).  For `K/k` an
algebraic closure and `C` an irreducible component of `X_K`: a reduced integral proper `K`-scheme
`Y` with a closed immersion `ι : Y → X_K` onto `C`, the restricted line bundle `L'` and the
`K`-linear system `W` spanned by the restrictions `c(s)` of the members `s ∈ V`; `W` is mobile with
image of dimension `≥ 2`, and `Z(c s) = Z(s)_K ∩ C`. -/
theorem exists_component_model [CharZero k] [IsIntegral X] [IsProper f]
    (V : LinSys f L) [FiniteDimensional k V] (hV : IsMobile V) (hdim : ImageDimGE 2 V)
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]
    (C : Set (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme))
    (hC : C ∈ irreducibleComponents
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme)) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of K)) (_ : IsIntegral Y) (_ : IsProper g)
      (ι : Y ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
      (_ : IsClosedImmersion ι) (L' : Y.Modules) (_ : IsInvertibleModule Y L')
      (W : LinSys g L') (_ : FiniteDimensional K W) (c : V → W),
      Set.range ι.base = C ∧ IsMobile W ∧ ImageDimGE 2 W ∧
        (∀ v w, c (v + w) = c v + c w) ∧ (∀ (a : k) v, c (a • v) = algebraMap k K a • c v) ∧
        Submodule.span K (Set.range c) = ⊤ ∧
        (∀ s : V, ι.base '' locus (c s) =
          C ∩ (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base ⁻¹' locus s) :=
  CM.exists_component_model_aux f V hV hdim K C hC

end KLOS.Bertini

end
