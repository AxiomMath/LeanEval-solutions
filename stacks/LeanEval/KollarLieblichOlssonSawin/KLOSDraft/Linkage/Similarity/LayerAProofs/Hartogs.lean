module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Local
public import StacksFrontier.AlgebraicGeometry.Divisors.HartogsExtension.TrivialOfFreeStalk
public import StacksFrontier.AlgebraicGeometry.Modules.InvertibleTrivialInCodimensionOne

set_option maxSynthPendingDepth 3

/-!
# Layer A: Hartogs-type extension for line bundles

Consequences of the `S₂` condition `DepthOK` used for the Hartogs extension step: depth at least
two at points where `DepthOK` holds and the local ring has dimension at least two, bijectivity of
restriction of global sections of an invertible module to an open `U` whose complement consists of such
points, and the resulting extension statement for ring sections.

## Main results
* `KLOS.Lsim.two_le_depth_of_depthOK` : `DepthOK` and dimension `≥ 2` imply depth `≥ 2`.
* `KLOS.Lsim.restriction_bijective_inv` : restriction of sections of an invertible module to `U` is bijective.
* `KLOS.Lsim.exists_ring_extension` : extension of ring sections from `U` to `Y`.

## References
* Stacks Project, Tag 0E9I (Hartogs-type extension).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim

variable {Y : Scheme.{u}}

theorem two_le_depth_of_depthOK {x : Y} (hx : DepthOK Y x)
    (h2 : (2 : ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk x)) :
    (2 : ℕ∞) ≤ Module.depth (Y.presheaf.stalk x) (IsLocalRing.maximalIdeal (Y.presheaf.stalk x))
      (Y.presheaf.stalk x) := by
  have hmin : (min 2 (ringKrullDim (Y.presheaf.stalk x)) : WithBot ℕ∞) = 2 := by
    exact min_eq_left (by exact_mod_cast h2)
  unfold DepthOK at hx
  rw [hmin] at hx
  exact WithBot.coe_le_coe.1 (by simpa using hx)

theorem restriction_bijective_inv [IsLocallyNoetherian Y] (N : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 N] (U : Y.Opens)
    (hU : ∀ x : Y, x ∉ (U : Set Y) → DepthOK Y x ∧ (2 : ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk x)) :
    Function.Bijective (N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
  haveI : N.IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible (X := Y) N
  refine restriction_bijective_of_depth_ge_two Y N U fun x hx => ?_
  obtain ⟨e⟩ := Stacks.InvertibleStalk.nonempty_linearEquiv_stalk N x
  have key := two_le_depth_of_depthOK (hU x hx).1 (hU x hx).2
  rwa [← Module.depth_eq_depth_of_linearEquiv _ e] at key

theorem exists_ring_extension [IsLocallyNoetherian Y] (U : Y.Opens)
    (hU : ∀ x : Y, x ∉ (U : Set Y) → DepthOK Y x ∧ (2 : ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk x))
    (r : Γ(Y, U)) : ∃ R : Γ(Y, ⊤), Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op R = r := by
  haveI : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (SheafOfModules.unit Y.ringCatSheaf) := Stacks.AlgebraicGeometry.Tag09NY.isInvertible_unit Y
  exact (restriction_bijective_inv (SheafOfModules.unit Y.ringCatSheaf) U hU).2 r

end KLOS.Lsim

end
