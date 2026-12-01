module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Transport

set_option maxSynthPendingDepth 3

/-!
# Interface of cluster L-link for 8.9.9: Queries Q4 (C-8.7.11) and Q3 (T-8.8.5)

For each query: (i) the topological predicate (`Q4`, `Q3` in `Defs.lean`, built from `|X|` and the
relation `~sa`), (ii) the equivalence with the algebraic property (`q4_iff_residueIso`,
`q3_iff_reduced`), (iii) `φ`-transport of the *algebraic* property
(`residueIso_iff_of_homeo`, `reduced_iff_of_homeo`) given that `φ` preserves `~sa`
(`SaPreserved φ (saOf X) (saOf Y)`, proved by cluster L-sim).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
  KLOS.LeanEvalDefs

universe u

namespace KLOS

namespace Link

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
  [IsLocallyNoetherian Y] {k l : Type u} [Field k] [Field l] [CharZero k] [CharZero l]
  {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of l)}

/-- **C-8.7.11 (Query 4), transport form.**  If `φ : |X| ≅ |Y|` preserves `~sa`, then for finite sets
`Z₁, Z₂` of closed nonsingular points of `X` whose images are closed nonsingular points of `Y`,
the reduced `0`-dimensional subschemes on `Z₁, Z₂` are `k`-isomorphic iff those on `φ Z₁, φ Z₂`
are `l`-isomorphic. -/
theorem residueIso_iff_of_homeo {n r : ℕ} (hX : Hr X k f n r) (hY : Hr Y l g n r) (φ : X ≃ₜ Y)
    (hsa : SaPreserved φ (saOf X) (saOf Y)) (Z₁ Z₂ : Set X)
    (h₁ : ∀ x ∈ Z₁, IsClosed {x} ∧ x ∈ nonsingularLocus X)
    (h₂ : ∀ x ∈ Z₂, IsClosed {x} ∧ x ∈ nonsingularLocus X)
    (h₁' : ∀ y ∈ φ '' Z₁, IsClosed {y} ∧ y ∈ nonsingularLocus Y)
    (h₂' : ∀ y ∈ φ '' Z₂, IsClosed {y} ∧ y ∈ nonsingularLocus Y) :
    ResidueIso f Z₁ Z₂ ↔ ResidueIso g (φ '' Z₁) (φ '' Z₂) := by
  rw [← q4_iff_residueIso hX Z₁ Z₂ h₁ h₂, ← q4_iff_residueIso hY _ _ h₁' h₂']
  exact q4_map hsa n r Z₁ Z₂

/-- **T-8.8.5 (Query 3), transport form.**  If `φ : |X| ≅ |Y|` preserves `~sa`, `H` is an ample
prime divisor and `C` a geometrically connected curve not in `H` with `C ∩ H ⊂ X^ns`, and the same
holds for `φ C`, `φ H` on `Y`, then `C ∩ H` is reduced iff `φ C ∩ φ H` is. -/
theorem reduced_iff_of_homeo {n r : ℕ} (hX : Hr X k f n r) (hY : Hr Y l g n r) (φ : X ≃ₜ Y)
    (hsa : SaPreserved φ (saOf X) (saOf Y)) (H : CodimOne X) (hH : saOf X H H) (C : Set X)
    (hC : IsClosed C ∧ IsIrreducible C) (hCd : topologicalKrullDim C = 1) (hCc : GeomConn f C)
    (hCH : ¬ C ⊆ PD H) (hns : ∀ x ∈ C ∩ PD H, x ∈ nonsingularLocus X)
    (hC' : IsClosed (φ '' C) ∧ IsIrreducible (φ '' C))
    (hCd' : topologicalKrullDim (φ '' C) = 1) (hCc' : GeomConn g (φ '' C))
    (hCH' : ¬ φ '' C ⊆ PD (codimOneEquiv φ H))
    (hns' : ∀ y ∈ φ '' C ∩ PD (codimOneEquiv φ H), y ∈ nonsingularLocus Y) :
    IsReduced (interSch C (PD H)) ↔
      IsReduced (interSch (φ '' C) (PD (codimOneEquiv φ H))) := by
  have hH' : saOf Y (codimOneEquiv φ H) (codimOneEquiv φ H) := (hsa H H).1 hH
  rw [← q3_iff_reduced hX H hH C hC hCd hCc hCH hns,
    ← q3_iff_reduced hY _ hH' _ hC' hCd' hCc' hCH' hns']
  exact q3_map hsa n r C H

end Link

end KLOS

end
