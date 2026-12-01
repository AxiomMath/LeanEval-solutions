module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.BigDiv

set_option maxSynthPendingDepth 3

/-!
# Higher cohomology of `L^m` is eventually constant

If `L ⊗ M ≅ P`, `P ≅ 𝒪(A)`, `M ≅ 𝒪(B)` for effective Cartier divisors `A, B` on which `L` is
ample, then `h^i(L^m)` is eventually constant in `m` for `i ≥ 2`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter

universe u

namespace KLOS.P648.NM.Big

open AlgebraicGeometry
open KLOS.P648.AmpleTwist (tens)
open Stacks.Divisors
open Stacks.SheafOfModules.Invertible (tensorPower)

attribute [local instance] HasDerivedCategory.standard

/-- `L^m` as the twist of the structure sheaf. -/
def tw1UnitIso {Y : Scheme.{u}} (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] (m : ℤ) :
    tw1 L m (SheafOfModules.unit Y.ringCatSheaf) ≅ tensorPower Y.presheaf Y.ringCatSheaf.2 L m :=
  Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor Y.presheaf Y.ringCatSheaf.2 _

theorem finrank_cohomology_shift_eq {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (DA DB : Y.IdealSheafData)
    (hampA : Scheme.Modules.IsAmple DA.subscheme ((Scheme.Modules.pullback DA.subschemeι).obj L))
    (hampB : Scheme.Modules.IsAmple DB.subscheme ((Scheme.Modules.pullback DB.subschemeι).obj L))
    (e : tens (negativeTwist DA : Y.Modules) L ≅ (negativeTwist DB : Y.Modules)) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ i : ℕ, 2 ≤ i →
      Module.finrank k (cohomologyOverField k f
        (tensorPower Y.presheaf Y.ringCatSheaf.2 L ((m + 1 : ℕ) : ℤ)) i) =
      Module.finrank k (cohomologyOverField k f
        (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) i) := by
  obtain ⟨NA, hNA⟩ := finrank_cohomology_negativeTwist_eq f DA L hampA
  obtain ⟨NB, hNB⟩ := finrank_cohomology_negativeTwist_eq f DB L hampB
  refine ⟨max NA NB, fun m hm i hi => ?_⟩
  have h1 := hNA (m + 1) (by omega) i hi
  have h2 := hNB m (by omega) i hi
  have h3 := finrank_cohomologyOverField_eq_of_iso k f
    (tw1_succ_iso L (negativeTwist DA : Y.Modules) (negativeTwist DB : Y.Modules) e (m : ℤ)) i
  have h4 := finrank_cohomologyOverField_eq_of_iso k f (tw1UnitIso L ((m + 1 : ℕ) : ℤ)) i
  have h5 := finrank_cohomologyOverField_eq_of_iso k f (tw1UnitIso L (m : ℤ)) i
  push_cast at h1 h4 ⊢
  omega

end KLOS.P648.NM.Big

end
