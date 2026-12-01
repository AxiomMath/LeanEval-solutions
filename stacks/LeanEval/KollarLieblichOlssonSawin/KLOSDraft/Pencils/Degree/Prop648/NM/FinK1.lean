module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.FinK1E

set_option maxSynthPendingDepth 3

/-!
# Surjectivity of restriction of sections to the zero scheme (cohomological step)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Classical Stacks.Ample
  MonoidalCategory Opposite
open Stacks.SheafOfModules.Invertible (tensorPower)

universe u

namespace KLOS.P648.NM

attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

variable {k : Type u} [Field k]

/-- **Cohomological step of Nakai–Moishezon (Lazarsfeld 1.3.1).**  Let `Y` be integral and proper
over `k`, `L` invertible, `s ≠ 0` a section of `L^m` with zero scheme `D`, and `L|_D` ample.  Then
`H⁰(Y, L^N) → H⁰(D, L^N|_D)` is surjective for all `N ≫ 0` divisible by `m`. -/
theorem exists_surjective_restrict_zeroScheme {Y : Scheme.{u}} [IsIntegral Y] {g : Y ⟶ Spec (.of k)}
    [IsProper g] (hY : ∃ (A : Y.Modules) (_ : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A),
      Scheme.Modules.IsAmple Y A)
    (L : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (m : ℕ) (hm : 1 ≤ m)
    (s : Γ(tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ), ⊤)) (hs : s ≠ 0)
    (hD : Scheme.Modules.IsAmple (Stacks.Chow.zeroSchemeOfSection Y
        (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) s).subscheme
        ((Scheme.Modules.pullback (Stacks.Chow.zeroSchemeOfSection Y
          (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) s).subschemeι).obj L)) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → m ∣ N →
      Function.Surjective (pullbackGlobalSections (Stacks.Chow.zeroSchemeOfSection Y
        (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) s).subschemeι
        (tensorPowModule Y L (N : ℤ))) := by
  haveI : IsInvertibleModule Y L :=
    inferInstanceAs (SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L)
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  haveI hMm1 : SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property
      (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) :=
    Stacks.SheafOfModules.Invertible.tensorPower_isInvertible Y.presheaf Y.ringCatSheaf.property L (m : ℤ)
  obtain ⟨sec, rfl⟩ : ∃ sec : (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)).sections,
      sec.eval (op ⊤) = s :=
    ⟨Stacks.PresheafOfModules.sectionOfTop _ s,
      Stacks.PresheafOfModules.sectionOfTop_val_top _ _⟩
  have hreg := isRegularSection_of_eval_top_ne_zero _ sec hs
  let τ : ∀ n : ℕ, (tensorPowModule Y L (n : ℤ) ⊗
      tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) ≅ tensorPowModule Y L ((n + m : ℕ) : ℤ) :=
    fun n => whiskerLeftIso (tensorPowModule Y L (n : ℤ)) (KLOS.Gen.tpowIso L m) ≪≫
      Stacks.Ample.tensorPowModuleAddIso Y L (n : ℤ) (m : ℤ) ≪≫
      Stacks.RelativeVeryAmple.tensorPowModuleCongr Y L (by push_cast; rfl)
  exact surjective_restrict_abstract (g := g) _ L sec hreg _ rfl m hm τ hD

end KLOS.P648.NM

end
