module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceMobileLeaf

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf A of `surface_pencil_uniform`: the special section `σ` (3a)

On a good surface `S = Zs` (normal projective, `A^{m₁}|_S` very ample for `a₁ ∣ m₁`) there is a
section `σ` of `A^{m₁}|_S` whose zero set is `D₀ ∪ ⋃_x D_x` with `D_x = closure {w_x}` the curves
`D_x ∩ S` and `D₀ = closure {d₀}` a further irreducible curve.

Proof sketch (book 8.5.12 step 2, condition (1)).  `I = 𝒪_S(−Σ_x D_x)` is a coherent ideal sheaf;
by Serre vanishing, for `m₁ ≫ 0` the sheaf `I ⊗ A^{m₁}` is globally generated, so its sections
define a mobile linear system `|m₁H − Σ D_x|` (sections of the reflexive sheaf
`𝒪_S(m₁H − Σ D_x)`) whose image has dimension `2`; Bertini irreducible II
(`KLOS.Bertini.bertini_16_irreducible` / `Tuple.bertini_step_uniform`) gives an irreducible
residual member `D₀`; for general `σ` the multiplicity of `D_x` is exactly `1` and `D₀ ≠ D_x`.
The thresholds (Serre vanishing for `I ⊗ A^{m}` and for the restriction from `X`) are bounded
uniformly on a generic set of `s'` by the Koszul resolution of `𝒪_S` on `X` (Serre vanishing on
`X` only) and generic flatness of the family of surfaces.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]
  {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X) [IsClosedImmersion ι]
  (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]

/-- The section `σ'` of `ι^*A^{m₁}` with `Z(σ') = D₀ ∪ ⋃_x D_x`. -/
def MobileQ (xs : Finset (CodimOne X)) (m₁ : ℕ) : Prop :=
  ∃ σ' : Γ(resMod ι A m₁, ⊤), ∀ wx : xs → CodimOne Zs,
    (∀ x, ι '' closure {(wx x).1} = closure {x.1.1} ∩ Set.range ι) →
    ∃ d₀ : CodimOne Zs, PencilShape (resMod ι A m₁) σ' (fun i : Option xs => i.elim d₀ wx)

/-- **Leaf A.** The special section exists uniformly on the general surfaces. -/
theorem surface_mobile_section
(hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (hn3 : 3 ≤ n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : c + 2 = n) (xs : Finset (CodimOne X))
    : SurfUniform (c := c) f A xs (fun Zs _ _ ι _ m₁ => MobileQ ι A xs m₁) := by
  obtain ⟨a₁, ha₁, N, h⟩ := (surface_mobile_bertini hX n hn hn3 A hA c hc xs).and
    (surface_mobile_sep hX n hn hn3 A hA c hc xs)
  refine ⟨a₁, ha₁, N, fun m' hm' => ?_⟩
  obtain ⟨M₂, U, hU, hQ⟩ := h m' hm'
  exact ⟨M₂, U, hU, fun s' hs' Zs _ _ ι _ hw m₁ hm ha =>
    mobileQ_of_parts ι A xs m₁ (hQ s' hs' Zs ι hw m₁ hm ha).1 (hQ s' hs' Zs ι hw m₁ hm ha).2⟩

end KLOS.Lsim.Dense

end
