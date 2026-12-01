module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianDef
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Permanence.Construct

set_option maxSynthPendingDepth 3

/-!
# Finite separable extensions of Hilbertian fields are Hilbertian ([FJ08, Cor. 12.2.3])
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS

theorem isHilbertian_of_finite {k K : Type*} [Field k] [Field K] [Algebra k K]
    [Module.Finite k K] [Algebra.IsSeparable k K] (h : IsHilbertian k) : IsHilbertian K := by
  intro g hirr hdeg hsep
  obtain ⟨f, D, P, hfirr, hfdeg, hfsep, hD, hdiv⟩ := exists_construction (k := k) g hirr hdeg hsep
  have hfpos : 0 < f.natDegree := by
    rw [hfdeg]; exact Nat.mul_pos hdeg Module.finrank_pos
  have hS := h f hfirr hfpos hfsep
  have hinj : Function.Injective (algebraMap k K) := (algebraMap k K).injective
  have hf0 : f ≠ 0 := hfirr.ne_zero
  have hg0 : g ≠ 0 := hirr.ne_zero
  have hlf : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  have hlg : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
  have hB : ({a : k | f.leadingCoeff.eval a = 0} ∪
      ((algebraMap k K) ⁻¹' {b : K | D.eval b = 0}) ∪
      ((algebraMap k K) ⁻¹' {b : K | g.leadingCoeff.eval b = 0})).Finite := by
    refine ((Polynomial.finite_setOf_isRoot hlf).union ?_).union ?_
    · exact (Polynomial.finite_setOf_isRoot hD).preimage hinj.injOn
    · exact (Polynomial.finite_setOf_isRoot hlg).preimage hinj.injOn
  have hT := hS.diff hB
  refine (hT.image hinj.injOn).mono ?_
  rintro _ ⟨a, ⟨ha, haB⟩, rfl⟩
  simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_preimage, not_or] at ha haB
  obtain ⟨⟨h1, h2⟩, h3⟩ := haB
  simp only [Set.mem_setOf_eq]
  refine irreducible_specialization g f D P hdeg hfdeg hdiv a ha ?_ h2 ?_
  · exact Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (by simpa using h1)
  · exact Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (by simpa using h3)

end KLOS

end
