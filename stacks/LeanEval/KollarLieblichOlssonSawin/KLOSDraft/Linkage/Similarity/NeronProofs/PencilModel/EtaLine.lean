module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.EtaFibreHtPts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.EtaFibre

set_option maxSynthPendingDepth 3

/-!
# `EtaLine`: `E_i ⟶ 𝔸¹_K` is dominant
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup GraphModel.instField GraphModel.instAlg

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}
  {hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) ∧
      Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V}
  [IsIntegral S] [IsLocallyNoetherian S] [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]

/-- The generic point of the fibre of `W` over `p i` maps to the generic point of `𝔸¹_K`: the fibre
meets the fibre of `W` over the generic point of `U₀` (`exists_pt_graphOver`), and a point
specializing to the generic point is the generic point. -/
theorem GraphModel.line_eq_genericPoint (P : GraphModel L s₀ s₁ gS r p V G J B hG) (i : Fin r)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)]
    (hbase : zeroSetOf L s₀ ∩ zeroSetOf L s₁ = Set.range p)
    (η : graphOver L s₀ s₁ gS P.Uo) (hη : closure {η} = P.fibreSet i) :
    graphOverToLine L s₀ s₁ gS P.Uo η = genericPoint 𝔸(PUnit.{u+1}; Spec (.of K)) := by
  classical
  set θ₀ := genericPoint 𝔸(PUnit.{u+1}; Spec (.of K)) with hθ₀
  obtain ⟨w0⟩ := (inferInstance : Nonempty (graphOver L s₀ s₁ gS P.Uo))
  have hw0 : graphOverToLine L s₀ s₁ gS P.Uo w0 ∈ P.Uo := by
    have := w0.2
    exact this
  have hθ : θ₀ ∈ P.Uo := by
    have hs : θ₀ ⤳ graphOverToLine L s₀ s₁ gS P.Uo w0 := genericPoint_specializes _
    exact hs.mem_open P.Uo.isOpen hw0
  have hS : ∀ x ∈ ({p i} : Set S), x ∈ zeroSetOf L s₀ ∩ zeroSetOf L s₁ := by
    intro x hx; rw [Set.mem_singleton_iff.1 hx, hbase]; exact ⟨i, rfl⟩
  obtain ⟨w, hw1, hw2⟩ := exists_pt_graphOver (gS := gS) P.Uo
    (hS _ rfl).1 (hS _ rfl).2 hθ
  have hwF : w ∈ P.fibreSet i := hw1
  rw [← hη] at hwF
  have hsp : η ⤳ w := specializes_iff_mem_closure.2 hwF
  have h1 := hsp.map (graphOverToLine L s₀ s₁ gS P.Uo).continuous
  rw [hw2] at h1
  exact (h1.antisymm (genericPoint_specializes _)).eq.symm ▸ rfl

end

end KLOS.Lsim

end
