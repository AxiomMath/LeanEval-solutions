module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.KStrEq
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.Geom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.BasisAmple

set_option maxSynthPendingDepth 3

/-!
# From irreducible, multiplicity-one members to geometrically integral prime divisors
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

theorem baseChangeProj_surjective (K : Type u) [Field K] [Algebra k K] :
    Function.Surjective (Bertini.baseChangeProj f K) := by
  haveI : Surjective (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    inferInstance
  haveI : Surjective (CategoryTheory.Limits.pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := inferInstance
  exact (CategoryTheory.Limits.pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))).surjective

/-- A closed set with irreducible preimage in `X_K` is `closure {y₀}` for a unique-ish `y₀`. -/
theorem supp_eq_closure_of_irreducible (F : Div X)
    (hirr : IsIrreducible (Bertini.baseChangeProj f (AlgebraicClosure k) ⁻¹' F.supp))
    (hcl : IsClosed F.supp) :
    ∃ y₀ : CodimOne X, F y₀ ≠ 0 ∧ F.supp = closure {y₀.1} := by
  have hirr' : IsIrreducible F.supp := by
    have hc : Continuous (Bertini.baseChangeProj f (AlgebraicClosure k)) :=
      (CategoryTheory.Limits.pullback.fst f
        (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).continuous
    have := hirr.image _ hc.continuousOn
    rwa [Set.image_preimage_eq _ (baseChangeProj_surjective _)] at this
  obtain ⟨η, hη⟩ := QuasiSober.sober hirr' hcl
  have hηs : η ∈ F.supp := hη.mem
  obtain ⟨Z, hZ, hηZ⟩ := BasisAmple.mem_supp_iff'.1 hηs
  refine ⟨Z, hZ, ?_⟩
  have hZs : Z.1 ∈ F.supp := BasisAmple.mem_supp_iff'.2 ⟨Z, hZ, subset_closure rfl⟩
  apply le_antisymm
  · rw [← hη.def]
    exact closure_minimal (Set.singleton_subset_iff.2 hηZ) isClosed_closure
  · exact closure_minimal (Set.singleton_subset_iff.2 hZs) hcl

/-- If `F = div t + E` is effective, has irreducible support after base change to `k̄`, and all
coefficients `≤ 1`, then `F = [y₀]` with `y₀` geometrically integral. -/
theorem prime_of_irreducible_mult (hX : NPVar X k f) (hdim : 2 ≤ topologicalKrullDim X) (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (t : X.functionField), t ≠ 0 → t ∈ L k E →
    IsIrreducible (Bertini.baseChangeProj S.g (AlgebraicClosure k) ⁻¹'
      (divisorOf t + E).supp) →
    (∀ y, divisorOf t y + E y ≤ 1) →
    IsClosed (divisorOf t + E).supp →
    ∃ y₀ : CodimOne X, divisorOf t + E = Div.ofSet {y₀} ∧ IsGeomIntegralDiv f y₀ := by
  letI := functionFieldAlgebra f
  intro S t ht htL hirr h1 hcl
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hS : S.g = f := KStr_g_eq S
  have hirr' : IsIrreducible (Bertini.baseChangeProj f (AlgebraicClosure k) ⁻¹'
      (divisorOf t + E).supp) := by rw [← hS]; exact hirr
  obtain ⟨y₀, hy₀, hsupp⟩ := supp_eq_closure_of_irreducible _ hirr' hcl
  have heff : Div.IsEffective (divisorOf t + E) :=
    ((mem_L k (Pdeg.isConstantField_of_npVar' hX)).1 htL).resolve_left ht
  refine ⟨y₀, ?_, ?_⟩
  · funext W
    by_cases hW : W = y₀
    · subst hW
      have h2 := heff W
      have h3 := h1 W
      have h4 : (divisorOf t + E) W ≠ 0 := hy₀
      simp only [Pi.add_apply] at h2 h3 h4
      simp only [Div.ofSet, Set.mem_singleton_iff, if_true]
      show divisorOf t W + E W = 1
      omega
    · have : (divisorOf t + E) W = 0 := by
        by_contra hne
        have : W.1 ∈ closure {y₀.1} := by
          rw [← hsupp]; exact BasisAmple.mem_supp_iff'.2 ⟨W, hne, subset_closure rfl⟩
        exact hW (BasisAmple.eq_of_mem_closure_codimOne this)
      simp only [Div.ofSet, Set.mem_singleton_iff, hW, if_false]
      exact this
  · unfold IsGeomIntegralDiv
    set D := (primeDivisorOf y₀).idealSheaf with hD
    have hsD : (D.support : Set X) = (divisorOf t + E).supp := by
      rw [hsupp]
      have := Stacks.Divisors.PrimeDivisor.support_eq_closure (primeDivisorOf y₀)
      rw [show (primeDivisorOf y₀).genericPoint = y₀.1 from
        Stacks.Divisors.PrimeDivisor.genericPoint_ofCoheightOne _ _] at this
      exact this
    have hGI : Bertini.Tuple.GI f D :=
      Bertini.Step.GI_of_irreducible_baseChange (AlgebraicClosure k) D (by rw [hsD]; exact hirr')
    haveI : PerfectField k := haveI := hX.charZero; PerfectField.ofCharZero
    haveI := (primeDivisorOf y₀).integral
    haveI : IsReduced D.subscheme := inferInstance
    haveI : GeometricallyReduced (D.subschemeι ≫ f) := geometricallyReduced_of_isReduced _
    haveI : GeometricallyIrreducible (D.subschemeι ≫ f) := hGI
    exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

end KLOS.HP647.Leaf

end
