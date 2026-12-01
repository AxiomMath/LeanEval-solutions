module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.NonvanishingTrivialization.Basic
public import StacksFrontier.AlgebraicGeometry.NonvanishingAffineIntersection.Basic
public import StacksFrontier.AlgebraicGeometry.NonvanishingOpen.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus

set_option maxSynthPendingDepth 3

/-!
# `σ` trivialises `L` off `Z(σ)` (leaf support for N3-Z)

For a global section `σ` of an invertible module `L` on a scheme `X`: the zero locus is the
complement of the nonvanishing locus (Stacks 01CY), multiplication by `σ` is bijective
`Γ(X, V) → Γ(L, V)` for opens `V ⊆ X_σ`, and `X_σ` is quasi-compact when `X` is.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits Opposite

universe u

namespace KLOS.Bertini.Jouanolou.PencilProofs

variable {X : Scheme.{u}} {L : X.Modules} [IsInvertibleModule X L]

theorem zeroLocus_eq_compl (s : Γ(L, ⊤)) :
    KLOS.Bertini.zeroLocus L s = (Stacks.Ample.nonvanishingLocus L s)ᶜ := by
  ext x
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    (inferInstance : IsInvertibleModule X L)
  have := AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L s x
  simp only [Set.mem_compl_iff, this, not_not]
  rfl

theorem bijective_smul_res (s : Γ(L, ⊤)) (V : X.Opens)
    (hV : (V : Set X) ⊆ Stacks.Ample.nonvanishingLocus L s) :
    Function.Bijective fun c : Γ(X, V) => c • L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s := by
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    (inferInstance : IsInvertibleModule X L)
  have hle : V ≤ Stacks.SheafOfModules.nonvanishingOpen (X := X.toRingedSpace) L
      (Stacks.SheafOfModules.sectionsOfTop L s) := by
    intro x hx
    have := Stacks.AmplePredicateBridge.coe_nonvanishingOpen_sectionsOfTop X L s
    exact (Set.ext_iff.mp this x).mpr (hV hx)
  exact Stacks.SheafOfModules.bijective_smul_eval_of_le_nonvanishingOpen (X := X.toRingedSpace) L
    (Stacks.SheafOfModules.sectionsOfTop L s) V hle

theorem mem_nonvanishingLocus_iff_isUnit (σ s : Γ(L, ⊤)) (W : X.Opens) (r : Γ(X, W))
    (hr : L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s =
      r • L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op σ)
    (x : X) (hx : x ∈ W) (hσ : x ∈ Stacks.Ample.nonvanishingLocus L σ) :
    x ∈ Stacks.Ample.nonvanishingLocus L s ↔ IsUnit (X.presheaf.germ W x hx r) := by
  have hσ' := (Stacks.Ample.mem_nonvanishingLocus_iff L σ x).mp hσ
  rw [← TopCat.Presheaf.Γgerm_res_apply (i := homOfLE (le_top : W ≤ ⊤)) L.presheaf x hx σ] at hσ'
  rw [Stacks.Ample.mem_nonvanishingLocus_iff,
    ← TopCat.Presheaf.Γgerm_res_apply (i := homOfLE (le_top : W ≤ ⊤)) L.presheaf x hx s, hr,
    Stacks.ModuleStalk.germ_smul, Stacks.ModuleStalk.smul_mem_maximalSmul_iff, not_or, not_not]
  exact and_iff_left hσ'

theorem map_map_top {V W : X.Opens} (h1 : W ≤ V) (h2 : V ≤ ⊤) (m : Γ(L, ⊤)) :
    L.presheaf.map (homOfLE h1).op (L.presheaf.map (homOfLE h2).op m) =
      L.presheaf.map (homOfLE (h1.trans h2)).op m := by
  rw [← ConcreteCategory.comp_apply, ← L.presheaf.map_comp]
  rfl

theorem isCompact_compl_zeroLocus [CompactSpace X] (s : Γ(L, ⊤)) :
    IsCompact (KLOS.Bertini.zeroLocus L s)ᶜ := by
  rw [zeroLocus_eq_compl, compl_compl]
  exact Stacks.NonvanishingAffineIntersection.isCompact_nonvanishingLocus L s

end KLOS.Bertini.Jouanolou.PencilProofs
end
