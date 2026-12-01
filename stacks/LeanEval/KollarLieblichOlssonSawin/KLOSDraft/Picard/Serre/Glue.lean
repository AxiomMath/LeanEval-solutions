module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections

set_option maxSynthPendingDepth 3

/-!
# Gluing sections over two disjoint pieces of a closed subscheme

Used for (S3): a section over `Z₁ ⊔ Z₂` with prescribed behaviour near each `Zᵢ`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace KLOS.Serre

section Glue

variable {T : Scheme.{u}}

/-- Gluing two sections of a module over two disjoint opens covering the scheme. -/
theorem exists_glue_disjoint (N : T.Modules) (U₁ U₂ : T.Opens)
    (hcov : U₁ ⊔ U₂ = ⊤) (hdis : U₁ ⊓ U₂ = ⊥) (a₁ : Γ(N, U₁)) (a₂ : Γ(N, U₂)) :
    ∃ τ : Γ(N, ⊤), N.presheaf.map (homOfLE (le_top : U₁ ≤ ⊤)).op τ = a₁ ∧
      N.presheaf.map (homOfLE (le_top : U₂ ≤ ⊤)).op τ = a₂ := by
  let F : TopCat.Sheaf Ab T := ⟨N.presheaf, N.isSheaf⟩
  let U : Bool → T.Opens := fun b => cond b U₁ U₂
  let sf : ∀ b, F.obj.obj (op (U b)) := fun b => match b with | true => a₁ | false => a₂
  have hc : TopCat.Presheaf.IsCompatible F.obj U sf := by
    have hbot : ∀ W : T.Opens, W = ⊥ → ∀ x y : F.obj.obj (op W), x = y := by
      rintro W rfl x y
      have := (TopCat.Sheaf.isTerminalOfEmpty F).isZero
      exact (AddCommGrpCat.isZero_iff_subsingleton.mp this).elim x y
    intro i j
    cases i <;> cases j
    · rfl
    · refine hbot _ ?_ _ _
      first | exact hdis | (rw [inf_comm]; exact hdis)
    · refine hbot _ ?_ _ _
      first | exact hdis | (rw [inf_comm]; exact hdis)
    · rfl
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' F U ⊤ (fun b => homOfLE le_top)
    (by rw [iSup_bool_eq]; exact le_of_eq hcov.symm) sf hc
  exact ⟨s, hs true, hs false⟩

/-- The nonvanishing locus depends only on the germs. -/
theorem mem_nv_congr_of_res_eq (N : T.Modules) (U : T.Opens) (x : T) (hx : x ∈ U)
    (τ τ' : Γ(N, ⊤))
    (h : N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op τ =
      N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op τ') :
    x ∈ Stacks.Ample.nonvanishingLocus N τ ↔ x ∈ Stacks.Ample.nonvanishingLocus N τ' := by
  have key : ∀ σ : Γ(N, ⊤), (N.presheaf.Γgerm x).hom σ =
      (N.presheaf.germ U x hx).hom (N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op σ) := by
    intro σ
    exact (TopCat.Presheaf.germ_res_apply N.presheaf (homOfLE (le_top : U ≤ ⊤)) x hx σ).symm
  simp only [Stacks.Ample.mem_nonvanishingLocus_iff, key, h]

/-- A global section of `N` over `T` which near the points of `T` lying over `Z₁` (resp. `Z₂`)
looks like `a₁` (resp. `a₂`), when `T` is covered by the two disjoint opens `ι⁻¹(Z₂ᶜ)`, `ι⁻¹(Z₁ᶜ)`. -/
theorem exists_section_nv_prescribed {W : Scheme.{u}} (ι : W ⟶ T) (N : W.Modules)
    (Z₁ Z₂ : Set T) (hZ₁ : IsClosed Z₁) (hZ₂ : IsClosed Z₂) (hd : Disjoint Z₁ Z₂)
    (hrange : Set.range ι.base ⊆ Z₁ ∪ Z₂) (a₁ a₂ : Γ(N, ⊤)) :
    ∃ τ : Γ(N, ⊤), (∀ w : W, ι.base w ∈ Z₁ →
        (w ∈ Stacks.Ample.nonvanishingLocus N τ ↔ w ∈ Stacks.Ample.nonvanishingLocus N a₁)) ∧
      (∀ w : W, ι.base w ∈ Z₂ →
        (w ∈ Stacks.Ample.nonvanishingLocus N τ ↔ w ∈ Stacks.Ample.nonvanishingLocus N a₂)) := by
  let U₁ : W.Opens := ι ⁻¹ᵁ ⟨Z₂ᶜ, hZ₂.isOpen_compl⟩
  let U₂ : W.Opens := ι ⁻¹ᵁ ⟨Z₁ᶜ, hZ₁.isOpen_compl⟩
  have hcov : U₁ ⊔ U₂ = ⊤ := by
    refine top_unique fun w _ => ?_
    rcases hrange ⟨w, rfl⟩ with h | h
    · exact Or.inl (fun h2 => Set.disjoint_left.mp hd h h2)
    · exact Or.inr (fun h1 => Set.disjoint_left.mp hd h1 h)
  have hdis : U₁ ⊓ U₂ = ⊥ := by
    refine bot_unique fun w ⟨h2, h1⟩ => ?_
    rcases hrange ⟨w, rfl⟩ with h | h
    · exact h1 h
    · exact h2 h
  obtain ⟨τ, h1, h2⟩ := exists_glue_disjoint N U₁ U₂ hcov hdis
    (N.presheaf.map (homOfLE (le_top : U₁ ≤ ⊤)).op a₁)
    (N.presheaf.map (homOfLE (le_top : U₂ ≤ ⊤)).op a₂)
  refine ⟨τ, fun w hw => ?_, fun w hw => ?_⟩
  · exact mem_nv_congr_of_res_eq N U₁ w (fun h2 => Set.disjoint_left.mp hd hw h2) τ a₁ h1
  · exact mem_nv_congr_of_res_eq N U₂ w (fun h1 => Set.disjoint_left.mp hd h1 hw) τ a₂ h2

end Glue

end KLOS.Serre

end
