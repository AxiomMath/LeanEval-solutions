module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwUW
public import CFSG.LieType.Chevalley.CoordinateFieldBaseChange
public import CFSG.LieType.Chevalley.LangRootRankOne
public import CFSG.LieType.Chevalley.GraphFixedRankOneImage
public import CFSG.LieType.Steinberg.Adjoint.BaseChange

/-!
# ³D₄(3) route P: base change of the adjoint group (sign-free toolkit)

`bcA f : adjointGroup τ K →* adjointGroup τ L` for a field map `f : K →+* L` (injective), sending
`xPar γ c ↦ xPar γ (f c)` and torus elements to torus elements, hence `UW K w k` into `UW L w k`.
`psi i : SL₂(K) →* adjointGroup τ K` is the simple-root `SL₂` (`simpleRootSL2`), compatible with `bcA`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Adjoint CFSG.LeanEval.Ore.TrialityD4Core.UW

variable {τ : Tag} {K L : Type} [Field K] [Field L] (f : K →+* L)

theorem bc_mem_adjointGroup {g : ModGL τ K} (hg : g ∈ adjointGroup τ K) :
    baseChangeGL f g ∈ adjointGroup τ L := by
  have hle : (adjointGroup τ K).map (baseChangeGL f) ≤ adjointGroup τ L := by
    rw [map_baseChangeGL_adjointGroup, Subgroup.closure_le]
    rintro _ ⟨i, c, rfl | rfl⟩
    exacts [xUnit_mem_adjointGroup i _, yUnit_mem_adjointGroup i _]
  exact hle (Subgroup.mem_map_of_mem _ hg)

/-- base change of the adjoint group -/
@[expose] def bcA : adjointGroup τ K →* adjointGroup τ L :=
  ((baseChangeGL f).comp (adjointGroup τ K).subtype).codRestrict _
    (fun g => bc_mem_adjointGroup f g.2)

theorem coe_bcA (g : adjointGroup τ K) :
    ((bcA f g : adjointGroup τ L) : ModGL τ L) = baseChangeGL f (g : ModGL τ K) := rfl

theorem bcA_injective : Function.Injective (bcA (τ := τ) f) := fun g g' h =>
  Subtype.ext (baseChangeGL_injective f (congrArg Subtype.val h))

theorem bcA_xPar (γ : Fin τ.rank → ℤ) (c : K) :
    bcA f (xPar (rootOperatorFamily τ) γ c) = xPar (rootOperatorFamily τ) γ (f c) := by
  by_cases h : IsRoot τ γ
  · rw [xPar_of_isRoot h, xPar_of_isRoot h]
    exact Subtype.ext (Units.ext ((baseChange_baseChangeEnd f _).unique
      (BaseChange.elt (rootOperatorFamily τ) _ c)))
  · rw [xPar_of_not_isRoot h, xPar_of_not_isRoot h, map_one]

theorem bc_torusElt (i : Fin τ.rank) (t : Kˣ) :
    baseChangeGL f (torusElt τ K i t) = torusElt τ L i (Units.map f.toMonoidHom t) := by
  refine Units.ext ((baseChange_baseChangeEnd f _).unique ?_)
  rw [torusElt, torusElt, Units.val_mul, Units.val_mul]
  have h := (BaseChange.weylElt (f := f) i t).mul (BaseChange.weylElt (f := f) i (-1))
  rwa [show Units.map f.toMonoidHom (-1) = -1 from Units.ext (by simp)] at h

theorem bcA_torusElement (i : Fin τ.rank) (t : Kˣ) :
    bcA f (torusElement τ K i t) = torusElement τ L i (Units.map f.toMonoidHom t) :=
  Subtype.ext (bc_torusElt f i t)

theorem bcA_rootGroup {γ : Fin τ.rank → ℤ} {x : adjointGroup τ K}
    (hx : x ∈ rootGroup (rootOperatorFamily τ) K γ) :
    bcA f x ∈ rootGroup (rootOperatorFamily τ) L γ := by
  by_cases h : IsRoot τ γ
  · obtain ⟨c, rfl⟩ := (mem_rootGroup_iff h x).1 hx
    rw [bcA_xPar]; exact xPar_mem h _
  · rw [rootGroup_of_not_isRoot h] at hx
    rw [Subgroup.mem_bot.1 hx, map_one]; exact one_mem _

theorem bcA_UW (w : (Fin τ.rank → ℤ) →+ ℤ) (k : ℤ) {y : adjointGroup τ K}
    (hy : y ∈ UW K w k) : bcA f y ∈ UW L w k := by
  have : UW K w k ≤ (UW L w k).comap (bcA f) := iSup₂_le fun γ hγ x hx =>
    rootGroup_le_UW w hγ.2 (bcA_rootGroup f hx)
  exact this hy

variable (τ K) in
/-- the simple-root `SL₂`, as a homomorphism into the adjoint group -/
@[expose] def psi (i : Fin τ.rank) : Matrix.SpecialLinearGroup (Fin 2) K →* adjointGroup τ K :=
  (simpleRootSL2 τ K i).codRestrict _ (simpleRootSL2_mem_adjointGroup i)

theorem coe_psi (i : Fin τ.rank) (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    ((psi τ K i A : adjointGroup τ K) : ModGL τ K) = simpleRootSL2 τ K i A := rfl

theorem psi_uSL (i : Fin τ.rank) (c : K) :
    psi τ K i (uSL c) = xPar (rootOperatorFamily τ) (Pi.single i 1) c := by
  rw [xPar_simple]
  exact Subtype.ext (by rw [coe_psi, simpleRootSL2_uSL]; exact ((rootOperatorFamily τ).eltUnit_simple i c).symm)

theorem psi_vSL (i : Fin τ.rank) (c : K) :
    psi τ K i (vSL c) = xPar (rootOperatorFamily τ) (-Pi.single i 1) c := by
  rw [xPar_neg_simple]
  exact Subtype.ext (by rw [coe_psi, simpleRootSL2_vSL]; exact ((rootOperatorFamily τ).eltUnit_neg_simple i c).symm)

theorem psi_HSL (i : Fin τ.rank) (t : Kˣ) : psi τ K i (HSL t) = torusElement τ K i t :=
  Subtype.ext (simpleRootSL2_HSL i t)

/-- homomorphisms out of `SL₂` agreeing on `uSL`, `vSL` agree -/
theorem sl2_hom_ext {G : Type*} [Group G] {φ ψ : Matrix.SpecialLinearGroup (Fin 2) K →* G}
    (hu : ∀ c, φ (uSL c) = ψ (uSL c)) (hv : ∀ c, φ (vSL c) = ψ (vSL c)) : φ = ψ :=
  MonoidHom.eq_of_eqOn_dense CFSG.LocalAnalysis.ComponentInitial.sl2_closure_upper_lower
    fun g hg => by
      rcases hg with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact hu c
      · exact hv c

theorem bcA_psi (i : Fin τ.rank) (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    bcA f (psi τ K i A) = psi τ L i (Matrix.SpecialLinearGroup.map f A) := by
  have h : (bcA f).comp (psi τ K i) = (psi τ L i).comp (Matrix.SpecialLinearGroup.map f) :=
    sl2_hom_ext (fun c => by simp only [MonoidHom.comp_apply, psi_uSL, bcA_xPar, map_uSL])
      (fun c => by simp only [MonoidHom.comp_apply, psi_vSL, bcA_xPar, map_vSL])
  exact DFunLike.congr_fun h A

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
