module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.ZeroLocus

set_option maxSynthPendingDepth 3

/-!
# Traces of global sections on `Z`, `W`, `Z ∩ W` (compatibility of restrictions)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift

variable {X : Scheme.{u}}

theorem range_redSubι {Z : Set X} (hZ : IsClosed Z) : Set.range (redSubι Z) = Z := by
  have h := Scheme.IdealSheafData.range_subschemeι (redIdeal Z)
  refine h.trans ?_
  simp [redIdeal, hZ.closure_eq]

theorem zeroAlong_pullbackGlobalSections {T : Scheme.{u}} (ι : T ⟶ X) (L : X.Modules)
    [IsInvertibleModule X L] (m : ℕ) (t : Γ(tensorPowModule X L m, ⊤)) :
    zeroAlong ι L m (pullbackGlobalSections ι _ t) =
      Set.range ι ∩ (Stacks.Ample.nonvanishingLocus _ t)ᶜ := by
  unfold zeroAlong
  rw [nonvanishingLocus_pullbackGlobalSections]
  ext x
  simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_preimage, Set.mem_inter_iff, Set.mem_range]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, rfl⟩, hy⟩
  · rintro ⟨⟨y, rfl⟩, hy⟩; exact ⟨y, hy, rfl⟩

theorem resAlong_pullbackGlobalSections {S T : Scheme.{u}} (ιS : S ⟶ X) (g : T ⟶ S)
    (L : X.Modules) [IsInvertibleModule X L] (m : ℕ) (t : Γ(tensorPowModule X L m, ⊤)) :
    resAlong ιS g L m (pullbackGlobalSections ιS _ t) = pullbackGlobalSections (g ≫ ιS) _ t :=
  AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp g ιS _ t

theorem resZ_pullbackGlobalSections (L : X.Modules) [IsInvertibleModule X L] (m : ℕ) (Z W : Set X)
    (t : Γ(tensorPowModule X L m, ⊤)) :
    resZ L m Z W (pullbackGlobalSections (redSubι Z) _ t) = pullbackGlobalSections (ιT Z W) _ t :=
  resAlong_pullbackGlobalSections _ _ L m t

theorem cast_pullbackGlobalSections {T : Scheme.{u}} {ι₁ ι₂ : T ⟶ X} (e : ι₁ = ι₂) (L : X.Modules)
    [IsInvertibleModule X L] (m : ℕ) (t : Γ(tensorPowModule X L m, ⊤)) :
    (congrArg (fun ι => SecAlong ι L m) e).mp (pullbackGlobalSections ι₁ _ t) =
      pullbackGlobalSections ι₂ _ t := by
  subst e; rfl

theorem resW_pullbackGlobalSections (L : X.Modules) [IsInvertibleModule X L] (m : ℕ) (Z W : Set X)
    (t : Γ(tensorPowModule X L m, ⊤)) :
    resW L m Z W (pullbackGlobalSections (redSubι W) _ t) = pullbackGlobalSections (ιT Z W) _ t := by
  unfold resW
  rw [resAlong_pullbackGlobalSections]
  exact cast_pullbackGlobalSections (snd_comp_eq Z W) L m t

end KLOS.Link.Lift

end
