module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonFamilyLisseLocus
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Generic lisse locus of `Rʳ π_! 𝓛` (BLUEPRINT-CS-L1.md, leaf A1)

For a lisse ℓ-adic sheaf `𝓛` on `X'` over the affine line `Spec R` (`R = 𝔽_p[r]` in the
application),
there is `g₀ ≠ 0`, divisible by any prescribed `h₀ ≠ 0` (e.g. `r (r - 1)`), such that over every
open
`V' ⊆ D(g₀)` all `Rʳ π'_! (𝓛|_{U'})` are lisse.  This is
`Stacks.EtaleCohomology.exists_ne_zero_dvd_forall_isLisse_higherDirectImageShriek`
(`higherDirectImageLisseLocusInput_higherDirectImageShriek` with `lowerShriekConstructibilityInput`)
re-exported in a form to be used by the `FibreSheaf` assembly; the instance wiring is
the one of `LaumonFamilyLisseLocus`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale

universe u

namespace DirichletWeylBound.CharSum

open Stacks.EtaleCohomology

variable (B : BigEtaleSite.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.1 T.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  (hR : schemeSizeBelow B.cutoff (Spec (.of R)))

/-- **Generic lisse locus of `Rʳ π_! 𝓛`**: for `π : X' ⟶ Spec R` separated of finite type and `𝓛`
lisse on `X'`, and `h₀ ≠ 0`, there is `g₀ ≠ 0` with `h₀ ∣ g₀` such that over every open
`V' ⊆ D(g₀)` every `Rʳ π'_! (𝓛|_{U'})` is lisse. -/
theorem exists_ne_zero_forall_isLisse_higherDirectImageShriek {U : B.Scheme}
    [IsNoetherian U.1] (g : U ⟶ Stacks.ArtinSchreier.specObject R B hR)
    [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)]
    [IsSeparated (B.inclusion.map g)] (L : LAdicSheaf.{u, u + 1} B U ℓ) (hL : L.IsLisse)
    (h₀ : R) (hh₀ : h₀ ≠ 0) :
    ∃ g₀ : R, g₀ ≠ 0 ∧ h₀ ∣ g₀ ∧ ∀ (V' U' : B.Scheme) [IsNoetherian V'.1] [IsNoetherian U'.1]
      (jV' : V' ⟶ Stacks.ArtinSchreier.specObject R B hR) (jU : U' ⟶ U) (g' : U' ⟶ V')
      [LocallyOfFiniteType (B.inclusion.map g')] [QuasiCompact (B.inclusion.map g')]
      [IsSeparated (B.inclusion.map g')]
      (jg' : CompactificationOf (Over.mk (B.inclusion.map g'))),
      IsOpenImmersion (B.inclusion.map jV') →
      Set.range (B.inclusion.map jV') ⊆ (PrimeSpectrum.basicOpen g₀ : Set (PrimeSpectrum R)) →
      IsPullback (B.inclusion.map jU) (B.inclusion.map g') (B.inclusion.map g)
        (B.inclusion.map jV') →
      ∀ r : ℕ, (LAdicSheaf.higherDirectImageShriek B ℓ g' jg'
        (LAdicSheaf.inverseImage jU L) r).IsLisse :=
  exists_ne_zero_dvd_forall_isLisse_higherDirectImageShriek B ℓ hR g L hL h₀ hh₀

end DirichletWeylBound.CharSum
