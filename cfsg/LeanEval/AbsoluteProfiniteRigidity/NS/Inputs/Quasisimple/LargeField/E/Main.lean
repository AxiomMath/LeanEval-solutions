module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Block
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Decomp

/-!
# Node `lf-E-main`: `AutCover (adjointGroup τ K) M` for `τ ∈ {E6, E7, E8}`

Assembly: `ex_decomp` gives `S = ∏ⱼ w j · P j · (w j)⁻¹` with `P j ∈ {X_k, Y_k}`; blocks
`ex_block_x/y` + `StdCover.conj` (conjugation costs nothing) + `StdCover.prod`
(`N · L` slots) give `StdCover univ (stdE τ K) (N * L)`; pad to a common `M` over the three tags
(`StdCover.mono_len`), then `autCover_of_stdCover` with `stdE_form`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.E

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley NikolovSegal.Quasisimple.LargeField.A
  NikolovSegal.Quasisimple.LargeField

/-- (`lf-E-stdcover`) For fixed `τ`: the whole group is `StdCover`ed with `N * L` slots. -/
theorem stdCover_univ : ∃ K₀ L : ℕ, ∀ τ : Tag, IsE τ → ∃ N : ℕ, ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → StdCover (Set.univ : Set (adjointGroup τ K)) (stdE τ K) (N * L) := by
  obtain ⟨K₀, L, hb⟩ := ex_block_sg
  refine ⟨K₀, L, fun τ hτ => ?_⟩
  obtain ⟨N, hN⟩ := ex_decomp τ
  refine ⟨N, fun K _ _ hK => ?_⟩
  obtain ⟨k, sg, g, hg⟩ := hN K
  have h1 := StdCover.prod (𝒜 := stdE τ K) (N := N) (L := L)
    (fun j => MulAut.conj (g j) '' Set.range (rootElt τ K (sg j) (k j)))
    (fun j => (hb τ hτ K hK (sg j) (k j)).conj (g j))
  refine h1.mono_set ?_
  intro x _
  obtain ⟨t, ht⟩ := hg x
  refine ⟨fun j => g j * rootElt τ K (sg j) (k j) (t j) * (g j)⁻¹, fun j => ⟨_, ⟨t j, rfl⟩, ?_⟩, ht⟩
  simp [MulAut.conj_apply]

/-- (`lf-E-main`) `AutCover` for the model groups, uniformly for `E6, E7, E8`. -/
theorem ex_autCover_adjoint : ∃ K₀ M : ℕ, ∀ τ : Tag, IsE τ → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → AutCover (adjointGroup τ K) M := by
  obtain ⟨K₀, L, h⟩ := stdCover_univ
  choose N hN using h
  have h6 : IsE Tag.E6 := Or.inl rfl
  have h7 : IsE Tag.E7 := Or.inr (Or.inl rfl)
  have h8 : IsE Tag.E8 := Or.inr (Or.inr rfl)
  refine ⟨K₀, (max (N _ h6) (max (N _ h7) (N _ h8))) * L, fun τ hτ K _ _ hK => ?_⟩
  have hle : N τ hτ ≤ max (N _ h6) (max (N _ h7) (N _ h8)) := by
    rcases hτ with rfl | rfl | rfl <;> simp
  exact autCover_of_stdCover (stdE_form hτ)
    ((hN τ hτ K hK).mono_len (Nat.mul_le_mul_right L hle))

end NikolovSegal.Quasisimple.LargeField.E
