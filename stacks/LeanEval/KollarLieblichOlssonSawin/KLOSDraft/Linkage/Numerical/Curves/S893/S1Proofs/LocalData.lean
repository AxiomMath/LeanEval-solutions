module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S1Proofs.Pow
public import StacksFrontier.AlgebraicGeometry.NonvanishingOpen.Basic
public import StacksFrontier.AlgebraicGeometry.SectionProduct.Basic

set_option maxSynthPendingDepth 3

/-!
# S1: local trivialisation data at the pole
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial TopologicalSpace

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} (M : C.Modules) [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 M]

/-- On a trivialising open `V`, the trivialising functions of `t₀ = f • t₁` satisfy `a = f b` on
`V ∩ U`. -/
theorem trivTop_rel {V : C.Opens}
    (τ : Stacks.SheafDescent.Trivialization C.presheaf M.val V) (t0 t1 : Γ(M, ⊤))
    (f : Γ(C, nvOpen M t1))
    (hf : resU (nvOpen M t1) t0 = f • resU (nvOpen M t1) t1) :
    C.presheaf.map (homOfLE (inf_le_left : V ⊓ nvOpen M t1 ≤ V)).op
        (Stacks.NonvanishingOpen.trivTop τ t0) =
      C.presheaf.map (homOfLE (inf_le_right : V ⊓ nvOpen M t1 ≤ nvOpen M t1)).op f *
        C.presheaf.map (homOfLE (inf_le_left : V ⊓ nvOpen M t1 ≤ V)).op
          (Stacks.NonvanishingOpen.trivTop τ t1) := by
  have hWV : V ⊓ nvOpen M t1 ≤ V := inf_le_left
  have hWU : V ⊓ nvOpen M t1 ≤ nvOpen M t1 := inf_le_right
  have key : ∀ s : Γ(M, ⊤),
      C.presheaf.map (homOfLE hWV).op (Stacks.NonvanishingOpen.trivTop τ s) =
        Stacks.NonvanishingOpen.triv τ (homOfLE hWV)
          (Stacks.TensorPowerTrivialize.resTop M s (V ⊓ nvOpen M t1)) := by
    intro s
    unfold Stacks.NonvanishingOpen.trivTop
    rw [← Stacks.NonvanishingOpen.triv_res τ (𝟙 V) (homOfLE hWV) (homOfLE hWV)]
    congr 1
    exact Stacks.TensorPowerTrivialize.res_resTop M s (homOfLE hWV)
  have key2 : ∀ s : Γ(M, ⊤),
      Stacks.TensorPowerTrivialize.resTop M s (V ⊓ nvOpen M t1) =
        M.presheaf.map (homOfLE hWU).op (resU (nvOpen M t1) s) :=
    fun s => (Stacks.TensorPowerTrivialize.res_resTop M s (homOfLE hWU)).symm
  rw [key, key, key2, key2, hf]
  rw [show M.presheaf.map (homOfLE hWU).op (f • resU (nvOpen M t1) t1) =
      C.presheaf.map (homOfLE hWU).op f •
        M.presheaf.map (homOfLE hWU).op (resU (nvOpen M t1) t1) from
    (M.val.map_smul _ _ _)]
  rw [Stacks.NonvanishingOpen.triv_smul]

theorem local_data (t0 t1 : Γ(M, ⊤)) (f : Γ(C, nvOpen M t1))
    (hf : resU (nvOpen M t1) t0 = f • resU (nvOpen M t1) t1)
    (p c : C) (hcp : c ⤳ p) (hp0 : p ∈ Stacks.Ample.nonvanishingLocus M t0)
    (hp1 : p ∉ Stacks.Ample.nonvanishingLocus M t1)
    (hc : c ∈ Stacks.Ample.nonvanishingLocus M t1) :
    ∃ a b : C.presheaf.stalk p, IsUnit a ∧ b ∈ IsLocalRing.maximalIdeal (C.presheaf.stalk p) ∧
      (C.presheaf.stalkSpecializes hcp).hom a =
        (C.presheaf.germ (nvOpen M t1) c hc).hom f * (C.presheaf.stalkSpecializes hcp).hom b := by
  obtain ⟨V, hpV, ⟨τ⟩⟩ := Stacks.SectionProduct.exists_trivialization_at M p
  have hcV : c ∈ V := hcp.mem_open V.isOpen hpV
  have hcW : c ∈ V ⊓ nvOpen M t1 := ⟨hcV, hc⟩
  refine ⟨(C.presheaf.germ V p hpV).hom (Stacks.NonvanishingOpen.trivTop τ t0),
    (C.presheaf.germ V p hpV).hom (Stacks.NonvanishingOpen.trivTop τ t1), ?_, ?_, ?_⟩
  · exact (Stacks.NonvanishingOpen.mem_nonvanishingLocus_iff_isUnit τ t0 hpV).1 hp0
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => hp1 ((Stacks.NonvanishingOpen.mem_nonvanishingLocus_iff_isUnit τ t1 hpV).2 hu)
  · have hrel := congrArg (C.presheaf.germ (V ⊓ nvOpen M t1) c hcW).hom
      (trivTop_rel M τ t0 t1 f hf)
    simp only [map_mul] at hrel
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
      TopCat.Presheaf.germ_res_apply] at hrel
    rw [TopCat.Presheaf.germ_stalkSpecializes_apply, TopCat.Presheaf.germ_stalkSpecializes_apply]
    exact hrel

end KLOS.S893
end
