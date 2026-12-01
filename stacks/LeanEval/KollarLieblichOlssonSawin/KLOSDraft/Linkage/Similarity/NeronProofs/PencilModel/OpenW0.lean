module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicClass

set_option maxSynthPendingDepth 3

/-!
# `OpenW0`: the open `W₀ = W ∖ ∪ E_i`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}
  {hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) ∧
      Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V}

/-- `W₀ = W ∖ ∪_i closure {η_i}`. -/
def GraphModel.W0 (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) :
    (graphOver L s₀ s₁ gS P.Uo).Opens :=
  ⟨(⋃ i, closure {(η i).1})ᶜ, (isClosed_iUnion_of_finite fun i => isClosed_closure).isOpen_compl⟩

theorem GraphModel.mem_W0_iff (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) (w : graphOver L s₀ s₁ gS P.Uo) :
    w ∈ P.W0 η ↔ ∀ i, ¬ (η i).1 ⤳ w := by
  change w ∈ (⋃ i, closure {(η i).1})ᶜ ↔ _
  simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, specializes_iff_mem_closure]


end

end KLOS.Lsim

end
