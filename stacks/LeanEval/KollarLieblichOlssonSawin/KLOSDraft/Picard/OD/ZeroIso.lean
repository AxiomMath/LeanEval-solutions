module

public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeCanonicalSection
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection

set_option maxSynthPendingDepth 3

/-!
# The zero scheme of a section is invariant under isomorphism of the invertible module

Copy of `KLOS.zeroScheme_iso` (`Reconstruction/Package/ClosedPtsZeroIso.lean`), without importing
`LinearSystems` (whose `KLOS.LinSys` clashes with `KLOS.Bertini.LinSys` in the Linkage files).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.ODB

variable {X : Scheme.{u}} {L M : X.Modules}
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]

theorem zeroScheme_ideal_iso' (ψ : L ≅ M) (s : Γ(L, ⊤)) (U : X.affineOpens) :
    (zeroScheme X M ((ψ.hom.val.app (op ⊤)).hom s)).ideal U = (zeroScheme X L s).ideal U := by
  have h1 := zeroScheme_ideal X M ((ψ.hom.val.app (op ⊤)).hom s) U
  have h2 := zeroScheme_ideal X L s U
  refine h1.trans (Eq.trans ?_ h2.symm)
  congr 1
  ext a
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨{ toFun := fun l => φ ((ψ.hom.val.app (op U.1)).hom l)
              map_add' := fun a b =>
                (congrArg φ (map_add (ψ.hom.val.app (op U.1)).hom a b)).trans (map_add φ _ _)
              map_smul' := fun c l =>
                (congrArg φ ((ψ.hom.val.app (op U.1)).hom.map_smul c l)).trans (φ.map_smul c _) },
      ?_⟩
    show φ _ = φ _
    congr 1
    exact (PresheafOfModules.naturality_apply ψ.hom.val (homOfLE (le_top : U.1 ≤ ⊤)).op s).symm
  · rintro ⟨φ, rfl⟩
    refine ⟨{ toFun := fun l => φ ((ψ.inv.val.app (op U.1)).hom l)
              map_add' := fun a b =>
                (congrArg φ (map_add (ψ.inv.val.app (op U.1)).hom a b)).trans (map_add φ _ _)
              map_smul' := fun c l =>
                (congrArg φ ((ψ.inv.val.app (op U.1)).hom.map_smul c l)).trans (φ.map_smul c _) },
      ?_⟩
    show φ _ = φ _
    congr 1
    have hnat := PresheafOfModules.naturality_apply ψ.hom.val (homOfLE (le_top : U.1 ≤ ⊤)).op s
    have hinv : (ψ.inv.val.app (op U.1)).hom ((ψ.hom.val.app (op U.1)).hom
        ((L.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op) s)) =
        (L.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op) s :=
      congrArg (fun f => ((f.val.app (op U.1)).hom
        ((L.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op) s))) ψ.hom_inv_id
    exact hinv.symm.trans (congrArg (fun y => (ψ.inv.val.app (op U.1)).hom y) hnat)

/-- The zero scheme of a section is unchanged by an isomorphism of invertible modules. -/
theorem zeroScheme_iso' (ψ : L ≅ M) (s : Γ(L, ⊤)) :
    zeroScheme X M ((ψ.hom.val.app (op ⊤)).hom s) = zeroScheme X L s :=
  Scheme.IdealSheafData.ext (funext fun U => zeroScheme_ideal_iso' ψ s U)

end KLOS.ODB

end
