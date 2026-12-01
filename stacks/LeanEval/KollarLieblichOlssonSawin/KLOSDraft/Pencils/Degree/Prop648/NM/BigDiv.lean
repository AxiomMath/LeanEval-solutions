module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.BigSeq
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Step.Kleiman
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeIdealSheaf
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeRegularSection
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
public import StacksFrontier.AlgebraicGeometry.AmpleSectionConnected.SectionsVanishing

set_option maxSynthPendingDepth 3

/-!
# Divisors cut out by sections, and the identity `ℐ_A ⊗ L ≅ ℐ_B`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter

universe u

namespace KLOS.P648.NM.Big

open AlgebraicGeometry
open KLOS.P648.AmpleTwist (tens)
open Stacks.Divisors

variable {Y : Scheme.{u}}

/-- If `L ⊗ M ≅ P`, `P ≅ 𝒪(A)`, `M ≅ 𝒪(B)` then `𝒪(-A) ⊗ L ≅ 𝒪(-B)`. -/
def negativeTwist_tens_iso (L M P : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 P]
    (DA DB : Y.IdealSheafData) [IsEffectiveCartierDivisor DA] [IsEffectiveCartierDivisor DB]
    (eP : tens L M ≅ P) (hA : P ≅ (invertibleSheaf DA : Y.Modules))
    (hB : M ≅ (invertibleSheaf DB : Y.Modules)) :
    tens (negativeTwist DA : Y.Modules) L ≅ (negativeTwist DB : Y.Modules) := by
  refine SheafOfModules.cancelTensorRightIso M ?_
  exact (Stacks.SheafOfModules.Invertible.tensorProductAssociator Y.presheaf Y.ringCatSheaf.2
        _ _ _ ≪≫
      Stacks.SheafOfModules.Invertible.tensorProductIso Y.presheaf Y.ringCatSheaf.2
        (Iso.refl _) (eP ≪≫ hA) ≪≫ invertibleSheafPairing' DA) ≪≫
    (Stacks.SheafOfModules.Invertible.tensorProductIso Y.presheaf Y.ringCatSheaf.2
        (Iso.refl _) hB ≪≫ invertibleSheafPairing' DB).symm

/-- Shifting the twist exponent by one: `G ⊗ L^{m+1} ≅ (G ⊗ L) ⊗ L^m`. -/
def tw1_succ_iso (L : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (G G' : Y.Modules) (e : tens G L ≅ G') (m : ℤ) : tw1 L (m + 1) G ≅ tw1 L m G' :=
  twistedSheafCongrIso G (fun _ : Fin 1 => L)
      (n₁ := fun _ => m + 1) (n₂ := Function.update (fun _ : Fin 1 => m) 0 (m + 1))
      (by funext i; fin_cases i; simp) ≪≫
    twistedSheafUpdateIso G (fun _ : Fin 1 => L) (fun _ => m) 0 ≪≫
    (twistedSheafTensorIso (fun _ : Fin 1 => L) G (fun _ => m) 0).symm ≪≫
    twistedSheafIsoOfIso (fun _ : Fin 1 => L) e (fun _ => m)

/-- On an integral scheme a nonzero global section of an invertible module `M` cuts out an
effective Cartier divisor `D` with `M ≅ 𝒪(D)`. -/
theorem exists_divisor_of_section [IsIntegral Y] (M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M] (t : Γ(M, ⊤)) (ht : t ≠ 0) :
    ∃ D : Y.IdealSheafData, IsEffectiveCartierDivisor D ∧
      Nonempty (M ≅ (invertibleSheaf D : Y.Modules)) := by
  have hreg : ∀ U : Y.Opens, Function.Injective fun r : Γ(Y, U) =>
      r • M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t :=
    fun U r r' h => AlgebraicGeometry.eq_of_smul_map_le_top_eq_of_isIntegral M t ht U h
  have e := AlgebraicGeometry.invertibleSheafIsoZeroScheme M t hreg
  have hc : IsEffectiveCartierDivisor (Stacks.Divisors.zeroScheme Y M t) := by
    have hs : ((Stacks.AmpleSectionConnected.sectionsEquivEvalTop Y M).symm t).eval (op ⊤) = t :=
      (Stacks.AmpleSectionConnected.sectionsEquivEvalTop Y M).apply_symm_apply t
    have := isEffectiveCartierDivisor_zeroScheme_of_eval_top_ne_zero Y M
      ((Stacks.AmpleSectionConnected.sectionsEquivEvalTop Y M).symm t) (by rw [hs]; exact ht)
    rw [hs] at this
    exact this
  exact ⟨_, hc, ⟨e⟩⟩

end KLOS.P648.NM.Big

end
