module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Frame

/-!
# Node `lf-SR-transport`: `StdCover` along a homomorphism intertwining the automorphism classes
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open NikolovSegal.Quasisimple NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.E NikolovSegal.Quasisimple.LargeField.A

universe u v

theorem sr_stdCover_of_hom {H : Type u} {G : Type v} [Group H] [Group G] (ι : H →* G)
    {𝒜H : Set (MulAut H)} {𝒜G : Set (MulAut G)}
    (hcomp : ∀ γ ∈ 𝒜G, ∃ γ' ∈ 𝒜H, ∀ x, ι (γ' x) = γ (ι x)) {S : Set H} {L : ℕ}
    (h : StdCover S 𝒜H L) : StdCover (ι '' S) 𝒜G L := by
  intro γ hγ
  choose γ' hγ'𝒜 hγ'c using fun l => hcomp (γ l) (hγ l)
  obtain ⟨c, hc⟩ := h γ' hγ'𝒜
  refine ⟨fun l => ι (c l), ?_⟩
  have := CoverSet.map ι hc (β' := fun l => MulAut.conj (ι (c l)) * γ l) (fun l x => by
    simp [MulAut.mul_apply, MulAut.conj_apply, hγ'c])
  exact this.mono subset_rfl (Set.subset_univ _)

end NikolovSegal.Quasisimple.LargeField.SR
