module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ReducedDivDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Ample

set_option maxSynthPendingDepth 3

/-!
# Charts of an ample divisor

For `E` ample (`IsBasisAmple`), `|E|` is base-point free: at each point `x` some `E' ∈ |E|`,
`E' = E + div f`, avoids `x`.  On the open set `X ∖ Supp E'` we get the chart `(U, f)` of `E`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {E : Div X}

theorem exists_chart_of_isBasisAmple (hE : IsBasisAmple X E) (x : X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∃ g, E.IsChart U g := by
  obtain ⟨E', hx⟩ := hE.2.1 1 le_rfl x
  obtain ⟨f, hf0, hf⟩ := E'.2.2
  have hopen : IsOpen ((E'.1.supp)ᶜ : Set X) :=
    hE.2.2.isOpen ⟨1, le_rfl, E', rfl⟩
  obtain ⟨W, hW, hxW, hWsub⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⟨_, hopen⟩ : X.Opens)) (x := x) hx
  refine ⟨W, hW, hxW, f, hf0, fun Z hZ => ?_⟩
  have h1 : E'.1 Z = 0 := by
    by_contra hne
    have : Z.1 ∈ E'.1.supp :=
      Set.mem_iUnion₂.2 ⟨Z, by simpa [Function.mem_support] using hne, subset_closure rfl⟩
    exact hWsub hZ this
  have h2 := hf Z
  simp only [Pi.sub_apply, one_smul] at h2
  omega

end KLOS

end
