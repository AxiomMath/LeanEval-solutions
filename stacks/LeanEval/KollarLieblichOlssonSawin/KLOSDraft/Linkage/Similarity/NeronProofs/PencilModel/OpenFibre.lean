module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.OpenFibreAux

set_option maxSynthPendingDepth 3

/-!
# `OpenFibre`: the fibre of `W ⟶ S` over a base point is irreducible

Over a point `x ∈ S` where both `s₀` and `s₁` vanish, the fibre of the graph closure
`Γ ⊂ 𝔸¹_S` is the whole line `𝔸¹_{κ(x)}` (the section `s₀ + t s₁` pulls back to `0`); hence the
fibre of `W = Γ|_{U₀}` over `x` is an open subset `U₀ ×_K Spec κ(x)` of `𝔸¹_{κ(x)}`, which is
irreducible.  So it has a generic point which generalises every point of the fibre.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {L : S.Modules}
  [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] {s₀ s₁ : Γ(L, ⊤)}
  {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}

/-- **Irreducibility of the fibre of `W ⟶ S` over a base point.**  Intended proof: `j :
𝔸¹_{κ(x)} = 𝔸¹_S ×_S Spec κ(x) ⟶ Γ` exists by `exists_factor_graphZ_iff` (the pulled back section is
`0 + t·0`); it hits every point of `Γ` over `x` (a point `w` of `Γ` over `x` gives
`Spec κ(w) ⟶ 𝔸¹_S` over `Spec κ(x) ⟶ S`, hence a point of the pullback mapping to `w`, and
`Γ ⟶ 𝔸¹_S` is injective).  The preimage of `W` is the nonempty open `j⁻¹(τ⁻¹ U₀)` of the integral
scheme `𝔸¹_{κ(x)}`, so irreducible; take the image of its generic point. -/
theorem exists_generic_fibre (Uo : (𝔸(PUnit.{u+1}; Spec (.of K))).Opens)
    (w : graphOver L s₀ s₁ gS Uo)
    (hw0 : graphOverToS L s₀ s₁ gS Uo w ∈ zeroSetOf L s₀)
    (hw1 : graphOverToS L s₀ s₁ gS Uo w ∈ zeroSetOf L s₁) :
    ∃ g : graphOver L s₀ s₁ gS Uo,
      graphOverToS L s₀ s₁ gS Uo g = graphOverToS L s₀ s₁ gS Uo w ∧
      ∀ w' : graphOver L s₀ s₁ gS Uo,
        graphOverToS L s₀ s₁ gS Uo w' = graphOverToS L s₀ s₁ gS Uo w → g ⤳ w' := by
  set x : S := graphOverToS L s₀ s₁ gS Uo w with hxdef
  obtain ⟨j, hj⟩ := exists_fibreLine (L := L) (s₀ := s₀) (s₁ := s₁) x hw0 hw1
  set W : (graphZ L s₀ s₁).Opens := graphToLine L s₀ s₁ gS ⁻¹ᵁ Uo with hW
  -- every point of `Γ` over `x` is in the image of `j`
  have hsurj : ∀ v : graphZ L s₀ s₁, (graphToS L s₀ s₁).base v = x → ∃ q, j.base q = v := by
    intro v hv
    obtain ⟨q, hq⟩ := exists_preimage_map_fromSpecResidueField x ((graphIotaV L s₀ s₁).base v) hv
    refine ⟨q, ?_⟩
    apply (graphIotaV L s₀ s₁).isClosedEmbedding.injective
    rw [← hq, ← hj]
    rfl
  -- the base point of `P`
  have hbase : ∀ q, (graphToS L s₀ s₁).base (j.base q) = x := by
    intro q
    have : j ≫ graphToS L s₀ s₁ =
        (𝔸(PUnit.{u+1}; Spec (S.residueField x)) ↘ Spec (S.residueField x)) ≫
          S.fromSpecResidueField x := by
      rw [graphToS_eq, ← Category.assoc, hj]
      exact AffineSpace.map_over _
    have h3 : (S.fromSpecResidueField x).base
        ((𝔸(PUnit.{u+1}; Spec (S.residueField x)) ↘ Spec (S.residueField x)).base q) = x :=
      Scheme.fromSpecResidueField_apply _ _
    have h2 : (graphToS L s₀ s₁).base (j.base q) = (S.fromSpecResidueField x).base
        ((𝔸(PUnit.{u+1}; Spec (S.residueField x)) ↘ Spec (S.residueField x)).base q) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← this]
    exact h2.trans h3
  haveI := irreducibleSpace_fibreLine x
  have hw' : (graphToS L s₀ s₁).base ((graphToLine L s₀ s₁ gS ⁻¹ᵁ Uo).ι.base w) = x := rfl
  obtain ⟨q0, hq0⟩ := hsurj _ hw'
  set η := genericPoint (𝔸(PUnit.{u+1}; Spec (S.residueField x))) with hη
  have hO : IsOpen (j.base ⁻¹' (W : Set (graphZ L s₀ s₁))) := W.isOpen.preimage j.continuous
  have hq0O : q0 ∈ j.base ⁻¹' (W : Set (graphZ L s₀ s₁)) := by
    show j.base q0 ∈ W
    rw [hq0]
    exact w.2
  have hηO : η ∈ j.base ⁻¹' (W : Set (graphZ L s₀ s₁)) :=
    (genericPoint_specializes q0).mem_open hO hq0O
  refine ⟨⟨j.base η, hηO⟩, ?_, ?_⟩
  · exact hbase η
  · intro w' hw'x
    obtain ⟨q, hq⟩ := hsurj _ hw'x
    have hqO : q ∈ j.base ⁻¹' (W : Set (graphZ L s₀ s₁)) := by
      show j.base q ∈ W
      rw [hq]
      exact w'.2
    have h1 : j.base η ⤳ j.base q := (genericPoint_specializes q).map j.continuous
    refine (graphToLine L s₀ s₁ gS ⁻¹ᵁ Uo).ι.isOpenEmbedding.isInducing.specializes_iff.1 ?_
    show j.base η ⤳ (graphToLine L s₀ s₁ gS ⁻¹ᵁ Uo).ι.base w'
    exact hq ▸ h1

end KLOS.Lsim

end
