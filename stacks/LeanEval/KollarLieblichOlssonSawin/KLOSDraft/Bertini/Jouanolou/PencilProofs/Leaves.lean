module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.PencilProofs.Trivialize
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericResidueField
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.ShrinkingConsequences

set_option maxSynthPendingDepth 3

/-!
# Leaves for `pencil_spread` (N3)

* `spread_of_ratio` (**N3-G**): the abstract spreading statement for a function `g` on a
  quasi-compact open `U` of an integral `k`-scheme.
* `exists_ratio_function` (**N3-Z**): translation of a ratio `σ'/σ` of sections of `L` into a
  function `g` on `U = X ∖ Z(σ)` with `Z(g - c) = Z(σ' - cσ) ∖ Z(σ)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Jouanolou.PencilProofs

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The constant `c ∈ k` as a section of `𝒪_X` over `U`. -/
def constSec (U : X.Opens) (c : k) : Γ(X, U) :=
  X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (f.appTop ((Scheme.ΓSpecIso (.of k)).inv c))

/-- The zero set of `h ∈ Γ(X, U)`: points `x ∈ U` where the germ of `h` lies in the maximal ideal. -/
def zeroSet (U : X.Opens) (h : Γ(X, U)) : Set X :=
  {x | ∃ hx : x ∈ U, X.presheaf.germ U x hx h ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x)}

/-- **N3-Z.** `σ` (nonzero at the generic point) trivialises `L` on the quasi-compact open
`U = X ∖ Z(σ)`; a ratio `τ = σ'/σ` is the germ of a function `g` on `U` (`g σ = σ'`), and
`Z(g - c) = Z(σ' - cσ) ∖ Z(σ)` since `σ` generates `L` on `U`.  Quasi-compactness of `U`:
`U = ⋃ D(σ|_{W_i})` over finitely many affine opens `W_i` trivialising `L`. -/
theorem exists_ratio_function [IsIntegral X] [QuasiCompact f] {L : X.Modules}
    [IsInvertibleModule X L] (V : LinSys f L) (σ σ' : V) (hσ : genericPoint X ∉ locus σ)
    (τ : X.functionField)
    (hτ : ∃ (U : X.Opens) (hU : genericPoint X ∈ U) (g : Γ(X, U)),
      g • L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (sec σ) =
        L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (sec σ') ∧
      X.presheaf.germ U (genericPoint X) hU g = τ) :
    ∃ (U : X.Opens) (hU : genericPoint X ∈ U) (g : Γ(X, U)),
      (U : Set X) = (locus σ)ᶜ ∧ IsCompact (U : Set X) ∧
      X.presheaf.germ U (genericPoint X) hU g = τ ∧
      ∀ c : k, zeroSet U (g - constSec f U c) = locus (σ' - c • σ) \ locus σ := by
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    (inferInstance : IsInvertibleModule X L)
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨U', hU', g', hg', hgerm'⟩ := hτ
  -- the open `U = X_σ`
  let U : X.Opens := Stacks.NonvanishingOpen.nonvanishingOpen X L (sec σ)
  have hUeq : (U : Set X) = (locus σ)ᶜ := by
    show Stacks.Ample.nonvanishingLocus L (sec σ) = _
    rw [locus, zeroLocus_eq_compl, compl_compl]
  have hηU : genericPoint X ∈ U := by
    have : genericPoint X ∈ (locus σ)ᶜ := hσ
    rwa [← hUeq] at this
  have hbij := bijective_smul_res (L := L) (sec σ) U (fun x hx => hx)
  obtain ⟨g, hg⟩ := hbij.2 (L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (sec σ'))
  change g • L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (sec σ) =
    L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (sec σ') at hg
  refine ⟨U, hηU, g, hUeq, ?_, ?_, ?_⟩
  · rw [hUeq]
    exact isCompact_compl_zeroLocus (L := L) (sec σ)
  · -- germs agree with the given ratio
    let W : X.Opens := U ⊓ U'
    have hW1 : W ≤ U := inf_le_left
    have hW2 : W ≤ U' := inf_le_right
    have hηW : genericPoint X ∈ W := ⟨hηU, hU'⟩
    have hinj := (bijective_smul_res (L := L) (sec σ) W (fun x hx => (show x ∈ (U : Set X) from hW1 hx))).1
    have e1 : X.presheaf.map (homOfLE hW1).op g • L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (sec σ) =
        L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (sec σ') := by
      have := congrArg (L.presheaf.map (homOfLE hW1).op) hg
      rw [Scheme.Modules.map_smul, map_map_top, map_map_top] at this
      exact this
    have e2 : X.presheaf.map (homOfLE hW2).op g' • L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (sec σ) =
        L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (sec σ') := by
      have := congrArg (L.presheaf.map (homOfLE hW2).op) hg'
      rw [Scheme.Modules.map_smul, map_map_top, map_map_top] at this
      exact this
    have hres : X.presheaf.map (homOfLE hW1).op g = X.presheaf.map (homOfLE hW2).op g' :=
      hinj (e1.trans e2.symm)
    rw [← hgerm', ← TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hW1) (genericPoint X) hηW,
      ← TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hW2) (genericPoint X) hηW, hres]
  · intro c
    have hrel : L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (sec (σ' - c • σ)) =
        (g - constSec f U c) • L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (sec σ) := by
      have h1 : sec (σ' - c • σ) = sec σ' - (f.appTop ((Scheme.ΓSpecIso (.of k)).inv c) : Γ(X, ⊤)) • sec σ := rfl
      rw [h1, map_sub, Scheme.Modules.map_smul, sub_smul, hg]
      rfl
    ext x
    have hxU : x ∈ U ↔ x ∈ Stacks.Ample.nonvanishingLocus L (sec σ) := Iff.rfl
    simp only [Set.mem_diff]
    show x ∈ zeroSet U (g - constSec f U c) ↔
      x ∈ KLOS.Bertini.zeroLocus L (sec (σ' - c • σ)) ∧ x ∉ KLOS.Bertini.zeroLocus L (sec σ)
    rw [zeroLocus_eq_compl, zeroLocus_eq_compl, Set.mem_compl_iff, Set.mem_compl_iff, not_not,
      ← hxU]
    constructor
    · rintro ⟨hx, hm⟩
      refine ⟨?_, hx⟩
      rw [mem_nonvanishingLocus_iff_isUnit (sec σ) _ U _ hrel x hx hx]
      rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm
    · rintro ⟨hn, hx⟩
      refine ⟨hx, ?_⟩
      rw [mem_nonvanishingLocus_iff_isUnit (sec σ) _ U _ hrel x hx hx] at hn
      rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

end KLOS.Bertini.Jouanolou.PencilProofs

end
