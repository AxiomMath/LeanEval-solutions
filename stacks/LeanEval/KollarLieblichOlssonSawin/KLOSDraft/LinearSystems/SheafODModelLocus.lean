module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODInvertible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Vanishing
public import StacksFrontier.AlgebraicGeometry.NonvanishingOpen.Basic

set_option maxSynthPendingDepth 3

/-!
# The nonvanishing locus of a section of `𝒪(D)`

For a locally principal divisor `D` and a section `f ∈ Γ(𝒪(D), ⊤)` (a rational function with
`div f + D ≥ 0`), the nonvanishing locus of `f` is the complement of `Supp (div f + D)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace Opposite

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] (D : Div X)

/-- The rational function underlying a global section of `𝒪(D)`. -/
def odSecVal (s : Γ(OD D, ⊤)) : X.functionField := (show odGroup D ⊤ from s).1

section
variable {U : X.Opens} (hU : (U : Set X).Nonempty) {g : X.functionField}
  (hg : ∀ Z : CodimOne X, Z.1 ∈ U → D Z + X.ord g Z.1 = 0) (hg0 : g ≠ 0)

/-- The sectionwise trivialization of `𝒪(D)` over `U` given by a generator `g`. -/
def odTrivialization : Stacks.SheafDescent.Trivialization X.presheaf (OD D).val U where
  θ W h := (odTrivEquiv D hU hg hg0 (leOfHom h)).symm
  θ_naturality {W W'} h h' m := by
    have h1 := odTriv_res D hU hg hg0 (leOfHom h) (leOfHom h')
      ((odTrivEquiv D hU hg hg0 (leOfHom h)).symm m)
    have h2 : odTriv D hU hg (leOfHom h) ((odTrivEquiv D hU hg hg0 (leOfHom h)).symm m) = m :=
      (odTrivEquiv D hU hg hg0 (leOfHom h)).apply_symm_apply m
    rw [h2] at h1
    change (odTrivEquiv D hU hg hg0 (leOfHom (h' ≫ h))).symm (odRes D (leOfHom h') m) =
      X.presheaf.map h'.op ((odTrivEquiv D hU hg hg0 (leOfHom h)).symm m)
    rw [LinearEquiv.symm_apply_eq]
    exact h1.symm

theorem odTrivTop_mul (s : Γ(OD D, ⊤)) :
    haveI : Nonempty U := ⟨⟨hU.some, hU.some_mem⟩⟩
    X.germToFunctionField U (odTrivialization D hU hg hg0 |>.θ U (𝟙 U)
        ((OD D).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s)) * g = odSecVal D s := by
  haveI : Nonempty U := ⟨⟨hU.some, hU.some_mem⟩⟩
  set a := (odTrivialization D hU hg hg0).θ U (𝟙 U)
    ((OD D).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) with ha
  have h1 : odTriv D hU hg le_rfl a = odRes D le_top s := by
    have := (odTrivEquiv D hU hg hg0 (le_refl U)).apply_symm_apply (odRes D le_top s)
    exact this
  have h2 := congrArg Subtype.val h1
  rw [odTriv_apply, odSMul_val, odRes_val_of_nonempty D le_rfl hU, odGerm_of_nonempty] at h2
  exact h2.trans (odRes_val_of_nonempty D le_top hU s)

end

theorem mem_nonvanishingLocus_od_iff {D : Div X} (hD : D.IsLocPrincipal) (s : Γ(OD D, ⊤))
    (hs : odSecVal D s ≠ 0) (z : X) :
    haveI := OD_isInvertibleModule hD
    z ∈ Stacks.Ample.nonvanishingLocus (OD D) s ↔
      z ∉ (divisorOf (odSecVal D s) + D).supp := by
  haveI := OD_isInvertibleModule hD
  obtain ⟨U, hzU, g, hg0, hg⟩ := hD z
  have hU : (U : Set X).Nonempty := ⟨z, hzU⟩
  haveI : Nonempty U := ⟨⟨z, hzU⟩⟩
  have hu : ∀ y : CodimOne X, z ∈ closure {y.1} → X.ord g⁻¹ y.1 = D y := by
    intro y hy
    have hyU : y.1 ∈ U := by
      have : y.1 ⤳ z := specializes_iff_mem_closure.2 hy
      exact this.mem_open U.isOpen hzU
    rw [ord_inv hg0]
    have := hg y hyU
    omega
  have heff : Div.IsEffective (divisorOf (odSecVal D s) + D) := by
    rcases (show ODCond D ⊤ (odSecVal D s) from (show odGroup D ⊤ from s).2) with h | ⟨-, h⟩
    · exact absurd h hs
    · intro Z
      have := h Z trivial
      simpa [divisorOf] using this
  refine Iff.symm ?_
  rw [mem_supp_iff_exists_mem_maximalIdeal (inv_ne_zero hg0) hu hs heff,
    Stacks.NonvanishingOpen.mem_nonvanishingLocus_iff_isUnit (odTrivialization D hU hg hg0) s hzU,
    ← IsLocalRing.notMem_maximalIdeal]
  refine not_iff_not.mpr ?_
  have hmul := odTrivTop_mul D hU hg hg0 s
  have hval : algebraMap (X.presheaf.stalk z) X.functionField
      ((X.presheaf.germ U z hzU).hom (Stacks.NonvanishingOpen.trivTop
        (odTrivialization D hU hg hg0) s)) = odSecVal D s * g⁻¹ := by
    rw [Scheme.algebraMap_germ_eq_germToFunctionField X hzU]
    rw [eq_mul_inv_iff_mul_eq₀ hg0]
    exact hmul
  constructor
  · rintro ⟨c, hc, hce⟩
    have : c = (X.presheaf.germ U z hzU).hom (Stacks.NonvanishingOpen.trivTop
        (odTrivialization D hU hg hg0) s) :=
      algebraMap_stalk_injective z (hce.trans hval.symm)
    exact this ▸ hc
  · intro h
    exact ⟨_, h, hval⟩

end KLOS

end
