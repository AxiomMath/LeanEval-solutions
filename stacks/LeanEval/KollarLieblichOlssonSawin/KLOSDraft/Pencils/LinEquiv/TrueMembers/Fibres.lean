module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Degrees
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Places

set_option maxSynthPendingDepth 3

/-!
# Degrees of fibres of a linear pencil
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.TrueMembers

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- The vertical prime divisors over the place of `y`. -/
def comps [Algebra k X.functionField] (F : IntermediateField k X.functionField) (y : CodimOne X) : Set (CodimOne X) :=
  {y' | IsVertical F y' ∧ pencilRing F y'.1 = pencilRing F y.1}

theorem poleDeg_nonneg (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (t : X.functionField) : 0 ≤ poleDeg k f d L t := by
  unfold poleDeg
  refine finsum_nonneg fun y => mul_nonneg (pole_nonneg t y) (degree_pos hX d hdX L hL y).le

/-- The reduced fibre over the finite place `q` has degree `deg q * e_t`, if all its components are
generically reduced. -/
theorem setDeg_comps_eq_poly (hX : NPVar X k f) (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    letI := functionFieldAlgebra f
    ∀ {t : X.functionField}, Transcendental k t → ∀ (y : CodimOne X) (q : Polynomial k),
      Irreducible q → 0 < X.ord (Polynomial.aeval t q) y.1 →
      (∀ y' ∈ comps (IntermediateField.adjoin k {t}) y, IsGenReduced (IntermediateField.adjoin k {t}) y') →
      setDeg (degree k f d L) (comps (IntermediateField.adjoin k {t}) y) =
        q.natDegree * poleDeg k f d L t := by
  letI := functionFieldAlgebra f
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hconst := algebraMap_mem_range_stalk (f := f)
  intro t ht y q hirr hqpos hred
  have ht0 := transcendental_ne_zero ht
  have hS : ∀ j : CodimOne X, j ∈ comps (IntermediateField.adjoin k {t}) y ↔
      Vert k (fun (y : CodimOne X) (g : X.functionField) => X.ord g y.1) t j ∧
        SameRing k (fun (y : CodimOne X) (g : X.functionField) => X.ord g y.1) t y j := by
    intro j
    unfold comps
    simp only [Set.mem_setOf_eq]
    rw [isVertical_iff, sameRing_iff]
  have hv : ∀ j : CodimOne X, IsOrd k (fun g : X.functionField => X.ord g j.1) := fun j => isOrd_ord hconst j
  have hred' : ∀ j ∈ comps (IntermediateField.adjoin k {t}) y, ∃ π ∈ IntermediateField.adjoin k {t}, π ≠ 0 ∧
      X.ord π j.1 = 1 := fun j hj => hred j hj
  have hq0 := hirr.ne_zero
  have hinj := transcendental_iff_injective.1 ht
  have hqne : Polynomial.aeval t q ≠ 0 := (map_ne_zero_iff _ hinj).2 hq0
  exact setDeg_eq_of_indicator hX d hdX L ht0 _ (h := Polynomial.aeval t q) hqne _ (fun j => by
    have := indicator_eq_finite_place (v := fun (y : CodimOne X) (g : X.functionField) => X.ord g y.1)
      ht hv y hirr hqpos _ hS hred' j
    simpa [Div.ofSet, pole] using this)

/-- The reduced fibre over the place of `y` has degree `m * e_t` with `m ≥ 1`, if all its
components are generically reduced. -/
theorem setDeg_comps_eq (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    letI := functionFieldAlgebra f
    ∀ {t : X.functionField}, Transcendental k t → ∀ y : CodimOne X,
      IsVertical (IntermediateField.adjoin k {t}) y →
      (∀ y' ∈ comps (IntermediateField.adjoin k {t}) y, IsGenReduced (IntermediateField.adjoin k {t}) y') →
      ∃ m : ℤ, 1 ≤ m ∧ setDeg (degree k f d L) (comps (IntermediateField.adjoin k {t}) y) =
        m * poleDeg k f d L t := by
  letI := functionFieldAlgebra f
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hconst := algebraMap_mem_range_stalk (f := f)
  intro t ht y hyv hred
  have ht0 := transcendental_ne_zero ht
  have hS : ∀ j : CodimOne X, j ∈ comps (IntermediateField.adjoin k {t}) y ↔
      Vert k (fun (y : CodimOne X) (g : X.functionField) => X.ord g y.1) t j ∧
        SameRing k (fun (y : CodimOne X) (g : X.functionField) => X.ord g y.1) t y j := by
    intro j
    unfold comps
    simp only [Set.mem_setOf_eq]
    rw [isVertical_iff, sameRing_iff]
  have hv : ∀ j : CodimOne X, IsOrd k (fun g : X.functionField => X.ord g j.1) := fun j => isOrd_ord hconst j
  have hred' : ∀ j ∈ comps (IntermediateField.adjoin k {t}) y, ∃ π ∈ IntermediateField.adjoin k {t}, π ≠ 0 ∧
      X.ord π j.1 = 1 := fun j hj => hred j hj
  have hyv' := (isVertical_iff y).1 hyv
  by_cases hneg : X.ord t y.1 < 0
  · refine ⟨1, le_rfl, ?_⟩
    refine (setDeg_eq_of_indicator hX d hdX L ht0 _ (h := 1) one_ne_zero 1 (fun j => ?_)).trans (by ring)
    have := indicator_eq_infinite_place (v := fun (y : CodimOne X) (g : X.functionField) => X.ord g y.1)
      ht hv y hyv' hneg _ hS hred' j
    simp only [Div.ofSet, ord_one, pole, one_mul, zero_add] at this ⊢
    exact this
  · push Not at hneg
    obtain ⟨q, hirr, hqpos⟩ := exists_finite_place (v := fun (y : CodimOne X) (g : X.functionField) => X.ord g y.1)
      ht hv y hyv' hneg
    refine ⟨q.natDegree, ?_, setDeg_comps_eq_poly hX d hdX L ht y q hirr hqpos hred⟩
    exact_mod_cast Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)

end KLOS.TrueMembers

end
