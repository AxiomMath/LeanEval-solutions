module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.PencilTransport
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.CofLemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.HPCofMembers

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Transport of `ℚ`-Cartier-cofinite fibres along `φ` for the linear pencils `HPLin f H`

For `𝒟 ∈ HPLin f H` all but finitely many members are `{y}` with `y ~sa H`
(`hpLin_cofiniteMembers`, from the explicit description of the fibres of a pair pencil); by
`sim_transport` their images are ample prime divisors on `Y`, which are `ℚ`-Cartier, so
`TPencil.map φ 𝒟` is a non-composite algebraic t-pencil on `Y` with cofinitely many `ℚ`-Cartier
fibres.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X Y : Scheme.{u}} {k l : Type u} [Field k] [Field l] {f : X ⟶ Spec (.of k)}
  {g : Y ⟶ Spec (.of l)} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X]
  [IsLocallyNoetherian Y] [IsProper f] [IsProper g]

/-- **Cofiniteness in book 6.4.7 / T-8.9.11**: all but finitely many members of `𝒟 ∈ HPLin f H`
are `{y}` with `y ~sa H` (the members `c ∈ k` with irreducible fibre `A_c = n_c [y_c]`;
`A_c ~ E ~ mH` and `H` ample give `[y_c]` ample).  Proof sketch: every vertical prime divisor
lies over a place `c ∈ k` or `∞` of `k(t/s)`; only finitely many fibres are reducible
(`finite_reducible`), and each fibre has finitely many components. -/
theorem hpLin_cofiniteMembers (hX : NPVar X k f) (d : ℕ) (hd : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) {H : CodimOne X} (hH : IsAmpleDiv (primeDiv H))
    {𝒟 : Set (Set (CodimOne X))} (h𝒟 : 𝒟 ∈ HPLin f H) :
    ∃ Ex : Set (Set (CodimOne X)), Ex.Finite ∧ ∀ D ∈ 𝒟, D ∉ Ex →
      ∃ y, D = {y} ∧ LinSimilarAmple (primeDiv y) (primeDiv H) :=
  hpLin_cofiniteMembers_proof hX d hd hdX hH h𝒟

/-- The images under `φ` of the members of `𝒟 ∈ HPLin f H` form a non-composite algebraic
t-pencil on `Y` with `ℚ`-Cartier fibres off a finite set (dimension `≥ 3`). -/
theorem hpLin_transport_cof (hX : NPVar X k f) (hY : NPVar Y l g) (d : ℕ) (hd2 : 2 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (φ : X ≃ₜ Y) {H : CodimOne X}
    (hH : IsAmpleDiv (primeDiv H)) {𝒟 : Set (Set (CodimOne X))} (h𝒟 : 𝒟 ∈ HPLin f H)
    (halg : IsAlgTPencil g (TPencil.map φ 𝒟)) :
    IsQCartierPencilCof g (TPencil.map φ 𝒟) := by
  have hd1 : 1 ≤ d := by omega
  haveI := Pencils.NPVar.compactSpace hY
  obtain ⟨Ex, hEx, hmem⟩ := hpLin_cofiniteMembers hX d hd1 hdX hH h𝒟
  refine isQCartierPencilCof_of_members hY _ halg
    ((fun S => codimOneEquiv φ '' S) '' Ex) (hEx.image _) ?_
  rintro _ ⟨D, hD, rfl⟩ hnot
  have hDEx : D ∉ Ex := fun h => hnot ⟨D, h, rfl⟩
  obtain ⟨y, rfl, hy⟩ := hmem D hD hDEx
  refine ⟨codimOneEquiv φ y, by simp, ?_⟩
  exact isQCartier_primeDiv_of_isAmpleDiv
    ((sim_transport hX hY d hd2 hdX φ y y).1.mp hy.1)

end KLOS

end
