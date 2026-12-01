module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.ConstantFunctions
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.Hartogs
import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.Local
import StacksFrontier.AlgebraicGeometry.UnitsNormalProper.Hartogs

set_option maxSynthPendingDepth 3

/-!
# Facts on `ord` and the rings `F ∩ 𝒪_{X,y}` used in `Core/Bounded.lean`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pcore

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

theorem compactSpace_of_npVar (hX : NPVar X k f) : CompactSpace X := by
  haveI := hX.isProper
  rw [compactSpace_iff_quasiCompact]
  rw [← Limits.terminal.comp_from f]
  haveI : QuasiCompact f := inferInstance
  infer_instance

theorem ord_one' : X.ord (1 : X.functionField) = 0 := by
  funext y
  have h := Scheme.ord_mul (x := y) (f := (1 : X.functionField)) (g := 1) one_ne_zero one_ne_zero
  rw [one_mul] at h
  simp only [Pi.zero_apply]
  omega

theorem ord_inv' {g : X.functionField} (hg : g ≠ 0) (y : X) : X.ord g⁻¹ y = - X.ord g y := by
  have h := Scheme.ord_mul (x := y) hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, ord_one'] at h
  simp only [Pi.zero_apply] at h
  omega

theorem ord_neg' {g : X.functionField} (hg : g ≠ 0) (y : X) : X.ord (-g) y = X.ord g y := by
  have h1 := Scheme.ord_mul (x := y) (f := (-1 : X.functionField)) (g := -1)
    (by simp) (by simp)
  have h2 := Scheme.ord_mul (x := y) (f := (-1 : X.functionField)) (g := g) (by simp) hg
  have h3 : ((-1 : X.functionField) * -1) = 1 := by ring
  rw [h3, ord_one'] at h1
  simp only [Pi.zero_apply] at h1
  rw [neg_one_mul] at h2
  omega

theorem ord_algebraMap_k (hX : NPVar X k f) (a : k) (y : X) :
    letI := functionFieldAlgebra f
    X.ord (algebraMap k X.functionField a) y = 0 := by
  haveI := hX.isProper
  letI := functionFieldAlgebra f
  by_cases ha : a = 0
  · subst ha
    simp
  have hconst := isConstantField_constantField X hX.normal f
  have : algebraMap k X.functionField a =
      algebraMap (constantField f) X.functionField (algebraMap k (constantField f) a) := rfl
  rw [this]
  exact ord_algebraMap_eq_zero (constantField f) hconst
    (by simpa using ha) y

theorem instNormal (hX : NPVar X k f) : AlgebraicGeometry.IsNormal X :=
  isNormal_of_isNormalScheme hX.normal

/-- A codimension-one local ring of an `NPVar` is a DVR. -/
theorem dvr_stalk (hX : NPVar X k f) (y : CodimOne X) :
    IsDiscreteValuationRing (X.presheaf.stalk y.1) :=
  haveI := instNormal hX
  Stacks.AlgebraicGeometry.UnitsNormalProper.isDiscreteValuationRing_stalk y.2

theorem mem_range_stalk_iff (hX : NPVar X k f) (y : CodimOne X) {g : X.functionField}
    (hg : g ≠ 0) :
    g ∈ Set.range (algebraMap (X.presheaf.stalk y.1) X.functionField) ↔ 0 ≤ X.ord g y.1 := by
  haveI := dvr_stalk hX y
  constructor
  · rintro ⟨a, rfl⟩
    exact Stacks.BombieriStepanov.ord_algebraMap_nonneg y.2 (by rintro rfl; simp at hg)
  · intro h
    exact Stacks.BombieriStepanov.exists_algebraMap_eq_of_ord_nonneg y.2 h

end KLOS.Pcore

end
