module

public import LeanEval.Ore.Lie.TwistedE6.G.SU6Unit
public import LeanEval.Ore.Lie.TwistedE6.G.RGLevi

/-!
# ²E₆ node 0: `NegLN 0, PosLN 0, G1N 0 ≤ range su6Hom` and `hHat j ≤ range su6Hom` (`j ≠ 0`), char 2
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Universal CFSG.LieType.Steinberg Matrix
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

theorem G1N0_le_range (h2 : (2 : k) = 0) (hθ : ∀ c, θ (θ c) = c) :
    G1N k θ (nf 0) ≤ (su6Hom θ).range :=
  iSup₂_le fun β hβ => twistedRootGroup_le_range h2 hθ ((mem_roots_iff k θ).1 hβ.1) hβ.2

theorem posLN0_le_range (h2 : (2 : k) = 0) (hθ : ∀ c, θ (θ c) = c) :
    PosLN k θ (nf 0) ≤ (su6Hom θ).range :=
  iSup₂_le fun β hβ => twistedRootGroup_le_range h2 hθ ((mem_roots_iff k θ).1 hβ.1) hβ.2.1

theorem negLN0_le_range (h2 : (2 : k) = 0) (hθ : ∀ c, θ (θ c) = c) :
    NegLN k θ (nf 0) ≤ (su6Hom θ).range :=
  iSup₂_le fun β hβ => twistedRootGroup_le_range h2 hθ ((mem_roots_iff k θ).1 hβ.1) hβ.2.1

theorem hHat_le_range (h2 : (2 : k) = 0) (hθ : ∀ c, θ (θ c) = c) {j : Fin (Tag.rank .F4)}
    (hj : j ≠ nf 0) : hHat k θ j ≤ (su6Hom θ).range := by
  refine (hHat_le_rankOne θ hθ j).trans (sup_le ?_ ?_)
  · refine twistedRootGroup_le_range h2 hθ (.basis j) ?_
    simp [Pi.single_apply]; exact fun h => hj h.symm
  · refine twistedRootGroup_le_range h2 hθ (isRoot_neg_single _ j) ?_
    simp [Pi.single_apply]; exact fun h => hj h.symm

end CFSG.LeanEval.Ore.TwistedE6Core
