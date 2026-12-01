module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.Factorization

set_option maxSynthPendingDepth 3

/-!
# Factoring through `cut ⊥ M s`

A morphism `g : Y ⟶ B` factors through the closed subscheme `Z(s₁, …, s_r)` of `B` cut out by
sections of finite locally free modules iff each pulled-back section `g^* sᵢ` vanishes.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Chow Stacks.Chow.SectionZeroScheme KLOS.Bertini

universe u

namespace KLOS.Ji.GC

theorem factorsThrough_cut_of_pullback_eq_zero {B Y : Scheme.{u}} {r : ℕ}
    (M : Fin r → B.Modules)
    [∀ i, AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (M i) 1]
    (s : ∀ i, Γ(M i, ⊤)) (g : Y ⟶ B)
    (h : ∀ i, pullbackGlobalSections g (M i) (s i) = 0) :
    ∃ π : Y ⟶ (cut ⊥ M s).subscheme, π ≫ (cut ⊥ M s).subschemeι = g := by
  rw [factorsThrough_ideal_iff_ideal_le_ker]
  unfold cut
  refine sup_le (by simp) (Finset.sup_le fun i _ => ?_)
  obtain ⟨a, ha⟩ := (pullbackGlobalSections_eq_zero_iff_factorsThrough (M i) 1 (s i) g).1 (h i)
  rw [← ha]
  exact (Scheme.IdealSheafData.ker_subschemeι _).symm.le.trans (Scheme.Hom.le_ker_comp _ _)

/-- Conversely, if `g` factors through `Z(s₁, …, s_r)`, each pulled-back section `g^* sᵢ` vanishes. -/
theorem pullback_eq_zero_of_factors_cut {B Y : Scheme.{u}} {r : ℕ}
    (M : Fin r → B.Modules)
    [∀ i, AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (M i) 1]
    (s : ∀ i, Γ(M i, ⊤)) (g : Y ⟶ B) (π : Y ⟶ (cut ⊥ M s).subscheme)
    (hπ : π ≫ (cut ⊥ M s).subschemeι = g) (i : Fin r) :
    pullbackGlobalSections g (M i) (s i) = 0 := by
  have hle : cut ⊥ M s ≤ g.ker := (factorsThrough_ideal_iff_ideal_le_ker _ g).1 ⟨π, hπ⟩
  refine (pullbackGlobalSections_eq_zero_iff_factorsThrough (M i) 1 (s i) g).2 ?_
  rw [factorsThrough_ideal_iff_ideal_le_ker]
  refine le_trans ?_ hle
  unfold cut
  exact le_sup_of_le_right (Finset.le_sup (f := fun i => zeroSchemeOfSection B (M i) (s i))
    (Finset.mem_univ i))

end KLOS.Ji.GC

end
