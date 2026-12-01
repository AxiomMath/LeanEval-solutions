module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.StepAVal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.StepABasic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.FibreCartier
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Pairs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Basic

set_option maxSynthPendingDepth 3

/-!
# Step A (book 6.4.7), part 3: fibre divisors of the pencil `k(t/s)`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS

universe u

namespace KLOS.StepA

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u}
  [Field k] [Algebra k X.functionField]

/-- The order function of a codimension-one point as a `DVal`. -/
def dvalAt (hκ : IsConstantField X k) (y : CodimOne X) : DVal k X.functionField where
  ord a := X.ord a y.1
  mul a b ha hb := Scheme.ord_mul ha hb
  add a b ha hb hab := by
    haveI := AlgebraicGeometry.isDiscreteValuationRing_stalk_of_coheight_eq_one y.2
    exact Scheme.ord_add hab
  const c hc := ord_algebraMap_eq_zero k hκ hc y.1

@[simp] theorem dvalAt_ord (hκ : IsConstantField X k) (y : CodimOne X) (a : X.functionField) :
    (dvalAt hκ y).ord a = X.ord a y.1 := rfl

theorem isVertical_iff (F : IntermediateField k X.functionField) (y : CodimOne X) :
    IsVertical F y ↔ ∃ a ∈ F, a ≠ 0 ∧ X.ord a y.1 < 0 := by
  unfold IsVertical pencilRing
  constructor
  · intro hy
    have : ∃ a ∈ F, a ∉ (algebraMap (X.presheaf.stalk y.1) X.functionField).range := by
      by_contra h
      push Not at h
      apply hy
      exact inf_eq_left.2 fun a ha => h a ha
    obtain ⟨a, haF, har⟩ := this
    have ha0 : a ≠ 0 := fun h => har (h ▸ Subring.zero_mem _)
    refine ⟨a, haF, ha0, ?_⟩
    by_contra h
    exact har ((Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y.2 ha0).2 (not_lt.1 h))
  · rintro ⟨a, haF, ha0, hneg⟩ h
    have : a ∈ F.toSubring ⊓ (algebraMap (X.presheaf.stalk y.1) X.functionField).range := by
      rw [h]; exact haF
    exact absurd ((Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y.2 ha0).1 this.2)
      (not_le.2 hneg)

theorem pencilRing_eq_iff (F : IntermediateField k X.functionField) (y y' : CodimOne X) :
    pencilRing F y.1 = pencilRing F y'.1 ↔
      ∀ a ∈ F, a ≠ 0 → (0 ≤ X.ord a y.1 ↔ 0 ≤ X.ord a y'.1) := by
  constructor
  · intro h a haF ha0
    rw [← KLOS.Pdeg.mem_pencilRing_iff_ord F y haF ha0, ← KLOS.Pdeg.mem_pencilRing_iff_ord F y' haF ha0, h]
  · intro h
    ext a
    by_cases haF : a ∈ F
    · by_cases ha0 : a = 0
      · subst ha0; simp [pencilRing]
      · rw [KLOS.Pdeg.mem_pencilRing_iff_ord F y haF ha0, KLOS.Pdeg.mem_pencilRing_iff_ord F y' haF ha0]
        exact h a haF ha0
    · simp [pencilRing, haF]

end KLOS.StepA

end
