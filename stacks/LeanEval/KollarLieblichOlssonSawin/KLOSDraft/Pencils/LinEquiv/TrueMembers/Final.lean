module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Genmin
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.E13
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Combin

set_option maxSynthPendingDepth 3

/-!
# True members of linear pencils: generic minimality and the converse (book 6.5.1, 6.5.5)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.TrueMembers

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- **Book 6.5.1 Fact** (corrected: the true member must be a member of the t-pencil). -/
theorem isGenMinMember_aux (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 → IsNonComposite F →
      IsLinearPencil F → ∀ S, IsTrueMember F S → S ∈ algTPencil F →
        IsGenMinMember (degree k f d L) (algTPencil F) S := by
  letI := functionFieldAlgebra f
  intro F hF hnc ⟨t, ht, hFt⟩ S htm hSmem
  subst hFt
  refine ⟨hSmem, ?_⟩
  obtain ⟨h, hh, e⟩ := exists_indicator_eq hX t ht S htm
  have hdeg := setDeg_eq_of_indicator hX d hdX L (transcendental_ne_zero ht) S hh 1
    (fun y => by simpa [pole] using e y)
  rw [pencilGenmin_eq hX d hdX L hL ht hF hnc, hdeg, one_mul]

/-- **Book 6.5.5 (degree comparison).** -/
theorem isTrueMember_aux (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 → IsNonComposite F →
      IsLinearPencil F → ∀ S, IsGenMinMember (degree k f d L) (algTPencil F) S →
        (∃ y ∈ S, IsVertical F y ∧ IsKRational F y) → IsTrueMember F S := by
  letI := functionFieldAlgebra f
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hconst := algebraMap_mem_range_stalk (f := f)
  intro F hF hnc ⟨t, ht, hFt⟩ S ⟨hSmem, hSdeg⟩ ⟨y, hyS, hyv, hkr⟩
  subst hFt
  have ht0 := transcendental_ne_zero ht
  have hw := degree_pos hX d hdX L hL
  rw [pencilGenmin_eq hX d hdX L hL ht hF hnc] at hSdeg
  have hSe : setDeg (degree k f d L) S = poleDeg k f d L t := by
    have := EReal.coe_eq_coe_iff.1 hSdeg
    exact_mod_cast this
  obtain ⟨y0, hy0v, hS0⟩ := (mem_algTPencil_iff _ _).1 hSmem
  have hSC : S ⊆ comps (IntermediateField.adjoin k {t}) y := by
    have hyring : pencilRing (IntermediateField.adjoin k {t}) y.1 =
        pencilRing (IntermediateField.adjoin k {t}) y0.1 := by
      rw [hS0] at hyS; exact hyS.2.1
    intro y' hy'
    rw [hS0] at hy'
    exact ⟨hy'.1, hy'.2.1.trans hyring.symm⟩
  have hS : ∀ j : CodimOne X, j ∈ comps (IntermediateField.adjoin k {t}) y ↔
      Vert k (fun (y : CodimOne X) (g : X.functionField) => X.ord g y.1) t j ∧
        SameRing k (fun (y : CodimOne X) (g : X.functionField) => X.ord g y.1) t y j := by
    intro j
    unfold comps
    simp only [Set.mem_setOf_eq]
    rw [isVertical_iff, sameRing_iff]
  have hv : ∀ j : CodimOne X, IsOrd k (fun g : X.functionField => X.ord g j.1) :=
    fun j => isOrd_ord hconst j
  have hyv' := (isVertical_iff y).1 hyv
  have htF : t ∈ IntermediateField.adjoin k {t} := IntermediateField.mem_adjoin_simple_self k t
  set C := comps (IntermediateField.adjoin k {t}) y with hCdef
  obtain ⟨Z, hZ1, hZ0, hZsum, hCfin, hπ⟩ : ∃ Z : CodimOne X → ℤ, (∀ j ∈ C, 1 ≤ Z j) ∧
      (∀ j ∉ C, Z j = 0) ∧ ∑ᶠ j, Z j * degree k f d L j = poleDeg k f d L t ∧ C.Finite ∧
      (∀ j ∈ C, Z j = 1 → ∃ π ∈ IntermediateField.adjoin k {t}, π ≠ 0 ∧ X.ord π j.1 = 1) := by
    by_cases hneg : X.ord t y.1 < 0
    · have hd := fun j => divisor_infinite_place (v := fun (y : CodimOne X) (g : X.functionField) => X.ord g y.1)
        ht hv y hyv' hneg C hS j
      have hfin := finite_support_pole hX ht0
      refine ⟨pole t, fun j hj => ?_, fun j hj => ?_, rfl, hfin.subset fun j hj => ?_, fun j hj hZ => ?_⟩
      · have := (hd j).1 hj
        simp only [pole]
        exact le_trans (by omega) (le_max_right _ _)
      · have := (hd j).2 hj
        simp only [pole]
        exact max_eq_left (by omega)
      · simp only [Function.mem_support]
        have := (hd j).1 hj
        simp only [pole]
        have : 0 < max 0 (-X.ord t j.1) := lt_max_of_lt_right (by omega)
        omega
      · have := (hd j).1 hj
        have hj1 : X.ord t j.1 = -1 := by
          simp only [pole] at hZ
          rw [max_eq_right (by omega)] at hZ
          omega
        refine ⟨t⁻¹, inv_mem htF, inv_ne_zero ht0, ?_⟩
        rw [KLOS.ord_inv ht0, hj1]; norm_num
    · push Not at hneg
      obtain ⟨a, ha⟩ := kRational_aux hconst y hkr t htF ht0 hneg
      have hta := ne_alg_of_transcendental ht a
      have hpos : 0 < X.ord (t - algebraMap k X.functionField a) y.1 := ha.resolve_left hta
      have hirr : Irreducible (Polynomial.X - Polynomial.C a : Polynomial k) :=
        Polynomial.irreducible_X_sub_C a
      have hQ : Polynomial.aeval t (Polynomial.X - Polynomial.C a : Polynomial k) =
          t - algebraMap k X.functionField a := by simp
      have hd := fun j => divisor_finite_place (v := fun (y : CodimOne X) (g : X.functionField) => X.ord g y.1)
        ht hv y hirr (by rw [hQ]; exact hpos) C hS j
      simp only [hQ, Polynomial.natDegree_X_sub_C, Nat.cast_one, one_mul] at hd
      have hZdef : ∀ j : CodimOne X, (X.ord (t - algebraMap k X.functionField a) j.1 + pole t j) =
          X.ord (t - algebraMap k X.functionField a) j.1 + max 0 (-X.ord t j.1) := fun j => rfl
      have hfin := finite_support_div_add_pole hX ht0 hta
        (fun j => X.ord (t - algebraMap k X.functionField a) j.1 + pole t j) (fun _ => rfl)
      refine ⟨fun j => X.ord (t - algebraMap k X.functionField a) j.1 + pole t j,
        fun j hj => ?_, fun j hj => ?_, finsum_div_add_pole_eq hX d hdX L ht0 hta _ (fun _ => rfl),
        hfin.subset fun j hj => ?_, fun j hj hZ => ?_⟩
      · have := (hd j).1 hj
        simp only [pole]
        omega
      · have := (hd j).2 hj
        simpa [pole] using this
      · simp only [Function.mem_support]
        have := (hd j).1 hj
        simp only [pole]
        omega
      · have := (hd j).1 hj
        simp only [pole] at hZ
        refine ⟨t - algebraMap k X.functionField a, sub_mem htF (IntermediateField.algebraMap_mem _ a),
          hta, ?_⟩
        omega
  obtain ⟨hSeq, hone⟩ := eq_of_sum_le (degree k f d L) Z S C hw hSC hZ1 hZ0 hCfin _ hZsum hSe
  refine ⟨y, hyv, hkr, hSeq, fun y' hy' => ?_⟩
  have hy'C : y' ∈ C := hSeq ▸ hy'
  exact hπ y' hy'C (hone y' hy'C)

end KLOS.TrueMembers

end
