module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrr
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceSmoothAssemble

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf B2 of `surface_pencil_uniform`: smooth integral members inside the regular locus (G6)

Let `σ` be any section of `L = A^{m₁}|_S` (`S` a good normal projective surface, `L` very ample).
For general `τ`:

* `V = S_reg` is open and `S ∖ V` is a finite set of closed points (`S` normal of dimension 2);
  `τ` does not vanish at any of them (`L` is bpf), so the member `Z(σ + uτ)` meets a singular point
  `q` only for the one value `u = −σ(q)/τ(q)`: finitely many bad `u`;
* off the base locus the members are smooth for all but finitely many `u`: `KLOS.Bertini.bertini_16_smooth`
  on the regular locus for the linear system, then generic smoothness (char `0`) for the pencil
  `S ∖ Bs ⟶ ℙ¹`;
* at a base point `p` (a regular point) the local equation `t` of `τ` is not in `m_p²` for general
  `τ` (vanishing to order `2` at some point of a `≤ 2`-dimensional family imposes `3` conditions,
  so is a proper closed condition on `τ` since `L` is very ample), so `σ + uτ ∈ m_p²` for at most one
  `u` per base point: the member is smooth at `p` for all but finitely many `u`;
* integrality of the members: by the irreducibility leaf `surface_irr_members` (reduced because
  smooth); an irreducible member `closure {b}` with `u₁ ≠ 0` exists (any `u₁ ≠ 0` in `G`).

**Decomposition.**  `surface_smooth_members` is the wiring of the leaves
`surface_nosing` (PencilSurfaceSmoothSing), `pencil_smooth_off_base` (PencilSurfaceSmoothOff),
`surface_base_smooth` (PencilSurfaceSmoothBase), `smoothRelDim_one_of_smAt` and `integral_of_smAt`
(PencilSurfaceSmoothBridge) and the proved facts (regular locus open with finite complement,
`finite_hits_sing`, `smoothFacts_of_parts` in PencilSurfaceSmoothAssemble), together with
`surface_irr_members`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]
  {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X) [IsClosedImmersion ι]
  (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]

/-- Smoothness facts for the pencil `(σ', τ')`, generic `τ'`. -/
def SmoothQ (xs : Finset (CodimOne X)) (m₁ : ℕ) : Prop :=
  ∀ σ' : Γ(resMod ι A m₁, ⊤), ∃ G' : Set (∀ _ : Fin 1, Γ(resMod ι A m₁, ⊤)),
    IsGeneric (ι ≫ f) (fun _ : Fin 1 => resMod ι A m₁) G' ∧
    ∀ τ' ∈ G', SmoothFacts (ι ≫ f) (resMod ι A m₁) σ' (τ' 0)

/-- **Leaf B2.** Smooth integral general members in the regular locus, uniformly on general
surfaces. -/
theorem surface_smooth_members
(hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (hn3 : 3 ≤ n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : c + 2 = n) (xs : Finset (CodimOne X))
    : SurfUniform (c := c) f A xs (fun Zs _ _ ι _ m₁ => SmoothQ (f := f) ι A xs m₁) := by
  have hgeo : SurfUniform (c := c) f A xs (fun Zs _ _ ι _ m₁ => SurfGeoQ f ι A m₁) :=
    SurfUniform.of_forall A xs hX _ fun m' s' Zs _ _ ι _ hw m₁ =>
      surfGeoQ_of_good hw.npvar hw.dim2 m₁
  have h := ((((hgeo.and (surface_nosing hX n hn hn3 A hA c hc xs)).and
    (surface_base_smooth hX n hn hn3 A hA c hc xs)).and
    (surface_irr_members hX n hn hn3 A hA c hc xs)))
  refine SurfUniform.map A h fun Zs _ _ ι _ m₁ ⟨⟨⟨hg, h1⟩, h3⟩, h4⟩ => ?_
  exact genQ_smoothFacts hg h1 h3 h4

end KLOS.Lsim.Dense

end
