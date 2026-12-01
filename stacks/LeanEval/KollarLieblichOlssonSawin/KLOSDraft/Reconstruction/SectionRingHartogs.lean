module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.DivisorDefs
public import StacksFrontier.AlgebraicGeometry.NormalExtension.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.NormalCodimensionOne

set_option maxSynthPendingDepth 3

/-!
# Algebraic Hartogs on a normal integral locally noetherian scheme (inputs for KLOS EF-15)

On a normal integral locally noetherian scheme `X`, an element of the function field lies in the
local ring `𝒪_{X,z}` iff its order of vanishing is `≥ 0` at all codimension-one points
generalizing `z` (a noetherian normal local domain is the intersection of its localizations at
height-one primes: Stacks 031T); the same holds for sections over an open set. Consequently an
element of `𝒪_{X,z}` is a unit iff its order of vanishing is `0` at all codimension-one points
generalizing `z`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- Local Hartogs: `g ∈ 𝒪_{X,z}` if `ord_y g ≥ 0` for all codimension-one `y` generalizing `z`. -/
theorem exists_stalk_of_ord_nonneg [IsNormal X] (z : X) (g : X.functionField)
    (h : ∀ y : X, coheight y = 1 → z ∈ closure ({y} : Set X) → 0 ≤ X.ord g y) :
    ∃ a : X.presheaf.stalk z, algebraMap (X.presheaf.stalk z) X.functionField a = g := by
  by_cases hg : g = 0
  · exact ⟨0, by simp [hg]⟩
  exact Scheme.mem_range_algebraMap_stalk_of_forall_zero_le_ord z hg
    (fun y hy hyz => h y hy (specializes_iff_mem_closure.1 hyz))

/-- An element of the stalk is a unit iff its order of vanishing is `0` at all codimension-one
points generalizing `z`. -/
theorem isUnit_stalk_iff [IsNormal X] (z : X) (a : X.presheaf.stalk z) (ha : a ≠ 0) :
    IsUnit a ↔ ∀ y : X, coheight y = 1 → z ∈ closure ({y} : Set X) →
      X.ord (algebraMap (X.presheaf.stalk z) X.functionField a) y = 0 := by
  have hne : algebraMap (X.presheaf.stalk z) X.functionField a ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 ha
  constructor
  · intro hu y hy hzy
    have h : y ⤳ z := specializes_iff_mem_closure.2 hzy
    have e : ∀ b : X.presheaf.stalk z, algebraMap (X.presheaf.stalk y) X.functionField
        (X.presheaf.stalkSpecializes h b) = algebraMap (X.presheaf.stalk z) X.functionField b :=
      fun b => Scheme.algebraMap_stalkSpecializes h b
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hne' : (algebraMap (X.presheaf.stalk z) X.functionField a)⁻¹ ≠ 0 := inv_ne_zero hne
    have h1 : 0 ≤ X.ord (algebraMap (X.presheaf.stalk z) X.functionField a) y :=
      (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy hne).1
        ⟨X.presheaf.stalkSpecializes h a, e a⟩
    have h2 : 0 ≤ X.ord (algebraMap (X.presheaf.stalk z) X.functionField a)⁻¹ y := by
      refine (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy hne').1
        ⟨X.presheaf.stalkSpecializes h v, ?_⟩
      rw [e]
      apply eq_inv_of_mul_eq_one_right
      rw [← map_mul, hv, map_one]
    rw [ord_inv hne] at h2
    omega
  · intro h
    obtain ⟨b, hb⟩ := exists_stalk_of_ord_nonneg z (algebraMap _ _ a)⁻¹ (fun y hy hzy => by
      rw [ord_inv hne, h y hy hzy]; simp)
    refine IsUnit.of_mul_eq_one b ?_
    apply FaithfulSMul.algebraMap_injective (X.presheaf.stalk z) X.functionField
    rw [map_mul, hb, map_one]
    exact mul_inv_cancel₀ hne

/-- Hartogs for sections over an open set `W`. -/
theorem exists_section_of_ord_nonneg [IsNormal X] (W : X.Opens) [Nonempty W]
    (g : X.functionField) (h : ∀ y ∈ W, coheight y = 1 → 0 ≤ X.ord g y) :
    ∃ s : Γ(X, W), X.germToFunctionField W s = g := by
  classical
  have hgen (V : X.Opens) (hV : Nonempty V) : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using hV)
  have hc : ∀ x : W, ∃ a : X.presheaf.stalk x.1,
      algebraMap (X.presheaf.stalk x.1) X.functionField a = g := fun x =>
    exists_stalk_of_ord_nonneg x.1 g (fun y hy hxy =>
      h y ((specializes_iff_mem_closure.2 hxy).mem_open W.isOpen x.2) hy)
  choose c hc using hc
  choose V hxV r hr using fun x : W => X.presheaf.germ_exist (x := x.1) (c x)
  let V' : W → X.Opens := fun x => V x ⊓ W
  let r' : ∀ x : W, X.presheaf.obj (Opposite.op (V' x)) := fun x =>
    X.presheaf.map (homOfLE (inf_le_left : V' x ≤ V x)).op (r x)
  have hne (x : W) : Nonempty (V' x) := ⟨⟨x.1, hxV x, x.2⟩⟩
  have hs : ∀ x : W, X.germToFunctionField (V' x) (r' x) = g := fun x => by
    have := hne x
    have hx' : x.1 ∈ V' x := ⟨hxV x, x.2⟩
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hx']
    have : X.presheaf.germ (V' x) x.1 hx' (r' x) = c x :=
      (X.presheaf.germ_res_apply (homOfLE (inf_le_left : V' x ≤ V x)) x.1 hx' (r x)).trans (hr x)
    rw [this, hc x]
  have hWle : ∀ x : W, V' x ≤ W := fun x => inf_le_right
  have hmem : ∀ x : W, x.1 ∈ V' x := fun x => ⟨hxV x, x.2⟩
  clear_value r' V'
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf V' r' := by
    intro x y
    have : Nonempty (V' x ⊓ V' y : X.Opens) :=
      ⟨⟨genericPoint X, hgen _ (hne x), hgen _ (hne y)⟩⟩
    apply X.germToFunctionField_injective (V' x ⊓ V' y : X.Opens)
    rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply]
    exact (hs x).trans (hs y).symm
  obtain ⟨t, ht, -⟩ :=
    X.sheaf.existsUnique_gluing' V' W (fun x => homOfLE (hWle x))
      (fun x hx => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩) r' hcompat
  refine ⟨t, ?_⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty W)
  have := hne x
  have hres : X.presheaf.map (homOfLE (hWle x)).op t = r' x := ht x
  show X.presheaf.germ W (genericPoint X) _ t = g
  rw [← X.presheaf.germ_res_apply (homOfLE (hWle x)) (genericPoint X) (hgen _ (hne x)) t, hres]
  exact hs x

end KLOS

end
