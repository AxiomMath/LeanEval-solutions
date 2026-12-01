module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Abstract
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import StacksFrontier.AlgebraicGeometry.Properties.NormalStalkDvr

set_option maxSynthPendingDepth 3

/-!
# Scheme-theoretic dictionary for true members (book E13)

`Scheme.ord · y` is an `IsOrd`; `pencilRing F y` is `{g ∈ F | g = 0 ∨ 0 ≤ ord_y g}`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.TrueMembers

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

theorem algebraMap_mem_range_stalk (y : X) (c : k) :
    letI := KLOS.functionFieldAlgebra f
    algebraMap k X.functionField c ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range := by
  letI := KLOS.functionFieldAlgebra f
  have hy : y ∈ (⊤ : X.Opens) := TopologicalSpace.Opens.mem_top y
  refine ⟨X.presheaf.germ ⊤ y hy (f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)), ?_⟩
  exact ConcreteCategory.congr_hom
    (X.presheaf.germ_stalkSpecializes hy (genericPoint_specializes y))
    (f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c))

section Dictionary

variable [Algebra k X.functionField] [IsNormal X]
  (hconst : ∀ (y : X) (c : k),
    algebraMap k X.functionField c ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range)

include hconst in
/-- `ord_y` is an order function on `K(X)` trivial on `k`. -/
theorem isOrd_ord (y : CodimOne X) : IsOrd k (fun x : X.functionField => X.ord x y.1) := by
  haveI := isDiscreteValuationRing_stalk_of_coheight_eq_one (X := X) y.2
  refine ⟨fun ha hb => Scheme.ord_mul ha hb, fun ha hb hab => Scheme.ord_add hab, ?_⟩
  intro c hc
  have hx : algebraMap k X.functionField c ≠ 0 := by simpa using hc
  have hx' : algebraMap k X.functionField c⁻¹ ≠ 0 := by simpa using hc
  have h1 := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y.2 hx).1 (hconst y.1 c)
  have h2 := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y.2 hx').1 (hconst y.1 c⁻¹)
  rw [map_inv₀, KLOS.ord_inv hx] at h2
  show X.ord (algebraMap k X.functionField c) y.1 = 0
  omega

theorem mem_pencilRing_iff (F : IntermediateField k X.functionField) (y : CodimOne X)
    (g : X.functionField) :
    g ∈ pencilRing F y.1 ↔ g ∈ F ∧ (g = 0 ∨ 0 ≤ X.ord g y.1) := by
  unfold pencilRing
  rw [Subring.mem_inf]
  change g ∈ F ∧ _ ↔ _
  refine and_congr Iff.rfl ?_
  by_cases hg : g = 0
  · simp [hg]
  · simp only [hg, false_or]
    exact Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y.2 hg

theorem isVertical_iff {t : X.functionField} (y : CodimOne X) :
    IsVertical (IntermediateField.adjoin k {t}) y ↔
      Vert k (fun (y : CodimOne X) (g : X.functionField) => X.ord g y.1) t y := by
  unfold IsVertical Vert
  constructor
  · intro h
    by_contra hv
    apply h
    ext g
    rw [mem_pencilRing_iff]
    change _ ↔ g ∈ IntermediateField.adjoin k {t}
    constructor
    · exact fun h => h.1
    · intro hg
      refine ⟨hg, ?_⟩
      by_cases hg0 : g = 0
      · exact Or.inl hg0
      · right
        by_contra hneg
        exact hv ⟨g, hg, hg0, not_le.1 hneg⟩
  · rintro ⟨g, hg, hg0, hlt⟩ heq
    have : g ∈ pencilRing (IntermediateField.adjoin k {t}) y.1 := by rw [heq]; exact hg
    rw [mem_pencilRing_iff] at this
    rcases this.2 with h | h
    · exact hg0 h
    · have hlt' : X.ord g y.1 < 0 := hlt
      omega

theorem sameRing_iff {t : X.functionField} (y y' : CodimOne X) :
    pencilRing (IntermediateField.adjoin k {t}) y'.1 = pencilRing (IntermediateField.adjoin k {t}) y.1 ↔
      SameRing k (fun (y : CodimOne X) (g : X.functionField) => X.ord g y.1) t y y' := by
  unfold SameRing
  constructor
  · intro h g hg hg0
    have h1 := mem_pencilRing_iff (k := k) (IntermediateField.adjoin k {t}) y g
    have h2 := mem_pencilRing_iff (k := k) (IntermediateField.adjoin k {t}) y' g
    have : g ∈ pencilRing (IntermediateField.adjoin k {t}) y'.1 ↔
        g ∈ pencilRing (IntermediateField.adjoin k {t}) y.1 := by rw [h]
    simp only [hg, hg0, true_and, false_or] at h1 h2
    rw [h1, h2] at this
    exact this.symm
  · intro h
    ext g
    rw [mem_pencilRing_iff, mem_pencilRing_iff]
    refine and_congr_right fun hgF => ?_
    by_cases hg0 : g = 0
    · simp [hg0]
    · simp only [hg0, false_or]
      exact (h g hgF hg0).symm

include hconst in
theorem kRational_aux {t : X.functionField} (y : CodimOne X)
    (hkr : IsKRational (IntermediateField.adjoin k {t}) y) :
    ∀ g ∈ IntermediateField.adjoin k {t}, g ≠ 0 → 0 ≤ X.ord g y.1 →
      ∃ a : k, g - algebraMap k X.functionField a = 0 ∨
        0 < X.ord (g - algebraMap k X.functionField a) y.1 := by
  intro g hg hg0 hnn
  have hmem : g ∈ pencilRing (IntermediateField.adjoin k {t}) y.1 :=
    (mem_pencilRing_iff _ y g).2 ⟨hg, Or.inr hnn⟩
  obtain ⟨a, ha⟩ := hkr g hmem
  refine ⟨a, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hne, hle⟩ := hcon
  have hv := isOrd_ord (k := k) hconst y
  have hnn' : 0 ≤ X.ord (g - algebraMap k X.functionField a) y.1 := by
    have := Nn.sub_alg hv (Or.inr hnn) a
    exact this.resolve_left hne
  have h0 : X.ord (g - algebraMap k X.functionField a) y.1 = 0 := le_antisymm hle hnn'
  apply ha
  refine ⟨(g - algebraMap k X.functionField a)⁻¹, ?_, mul_inv_cancel₀ hne⟩
  rw [mem_pencilRing_iff]
  refine ⟨inv_mem (sub_mem hg (IntermediateField.algebraMap_mem _ a)), Or.inr ?_⟩
  rw [KLOS.ord_inv hne, h0]; simp

end Dictionary

end KLOS.TrueMembers

end
