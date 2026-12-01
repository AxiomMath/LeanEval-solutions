module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.WeilFrame
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.ZeroSupp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.ZeroDiv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.BridgeConv
public import StacksFrontier.AlgebraicGeometry.Divisors.DivisorStalkResidueCokernel

set_option maxSynthPendingDepth 3

/-!
# A section with integral zero scheme has divisor a prime divisor (multiplicity one)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.Lsim Opposite Stacks.Divisors

universe u

namespace KLOS.ODB

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]

theorem ordAt_eq_primeDiv_of_integral' (t : Γ(M, ⊤)) (ht : genVal M t ≠ 0)
    (hint : AlgebraicGeometry.IsIntegral (Stacks.Chow.zeroSchemeOfSection X M t).subscheme) :
    ∃ H : CodimOne X, ∀ y : CodimOne X, ordAt M (genVal M t) y.1 = primeDiv H y := by
  set E := Stacks.Chow.zeroSchemeOfSection X M t with hE
  have hsupp : (E.support : Set X) = zeroSetOf M t := zeroSchemeOfSection_support_eq_zeroSetOf M ht
  haveI := hint
  have hgen : IsGenericPoint (E.subschemeι (_root_.genericPoint (E.subscheme : Type u)))
      (E.support : Set X) := by
    have h := (genericPoint_spec E.subscheme).image E.subschemeι.continuous
    simpa [E.range_subschemeι, E.support.isClosed.closure_eq] using h
  set p := E.subschemeι (_root_.genericPoint (E.subscheme : Type u)) with hp
  have hpmem : p ∈ zeroSetOf M t := by rw [← hsupp]; exact hgen.mem
  have h1 := zeroSetOf_eq_iUnion ht
  have hpmem' : p ∈ ⋃ y ∈ {y : CodimOne X | y.1 ∈ zeroSetOf M t}, closure {y.1} := h1 ▸ hpmem
  simp only [Set.mem_iUnion] at hpmem'
  obtain ⟨H, hH, hpH⟩ := hpmem'
  have hHp : H.1 ∈ closure {p} := by
    have := hgen.def
    rw [this, hsupp]; exact hH
  have hpeq : p = H.1 :=
    ((specializes_iff_mem_closure.mpr hpH).antisymm (specializes_iff_mem_closure.mpr hHp)).eq.symm
  have hz : zeroSetOf M t = closure {H.1} := by
    rw [← hsupp, ← hgen.def, hpeq]
  have key : ∀ x : X, x = p →
      IdealSheafData.stalk E x = IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    rintro x rfl
    exact IdealSheafData.stalk_subschemeι_genericPoint_eq_maximalIdeal E
  have hmax := key H.1 hpeq.symm
  obtain ⟨a, hspan, ha0, hao⟩ := exists_stalk_zeroScheme_eq_span M t ht H.1
  refine ⟨H, fun y => ?_⟩
  by_cases hyH : y = H
  · subst hyH
    haveI := isDiscreteValuationRing_stalk_of_coheight_eq_one y.2
    have hirr : Irreducible a :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer a).2 (by rw [← hmax]; exact hspan)
    have hord : Ring.ord (X.presheaf.stalk y.1) a = (1 : ℕ) := by
      simpa using Ring.ord_of_irreducible hirr
    rw [← hao y (subset_closure rfl), Stacks.Chow.ord_algebraMap_eq_ringOrd y.2 hirr.ne_zero hord]
    simp [primeDiv]
  · have h2 := ordAt_genVal_nonneg t y.1
    have h3 : ¬ 0 < ordAt M (genVal M t) y.1 := by
      rw [ordAt_pos_iff_mem_zeroSetOf ht y, hz]
      exact codimOne_notMem_closure hyH
    simp [primeDiv, Pi.single_eq_of_ne hyH]
    omega

end KLOS.ODB

end
