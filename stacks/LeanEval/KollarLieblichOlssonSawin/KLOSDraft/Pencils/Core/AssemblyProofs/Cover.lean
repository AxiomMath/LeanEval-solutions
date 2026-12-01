module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.BoundedMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.Krull
import StacksFrontier.AlgebraicGeometry.Curves.SingularGenusZero
import StacksFrontier.AlgebraicGeometry.Algebraization.CurveThroughPoints
import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.Local
import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.Local.HeightOnePrimeDictionary

set_option maxSynthPendingDepth 3

/-!
# Every closed point lies in a fibre (cover axiom of `|D|_t`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pcore

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- A vertical codimension-one point exists. -/
theorem exists_vertical (hX : NPVar X k f) (F : PencilField f) (hF : F.IsPencil f) :
    ∃ y : CodimOne X, pVertical f F y := by
  letI := functionFieldAlgebra f
  obtain ⟨t, htF, ht⟩ := exists_nonconstant_mem F hF
  obtain ⟨y, hy⟩ := exists_ord_pos hX ht 0
  have ht0 : t ≠ 0 := fun h => ht ⟨0, by simp [h]⟩
  refine ⟨y, isVertical_of_ord_pos hX F htF ht0 ?_⟩
  simpa using hy

theorem exists_mem_maximalIdeal_pencil (hX : NPVar X k f) (F : PencilField f)
    {x : X} (hx : IsClosed ({x} : Set X)) (a : X.presheaf.stalk x)
    (hsF : algebraMap (X.presheaf.stalk x) X.functionField a ∈ F)
    (hs : letI := functionFieldAlgebra f
      algebraMap (X.presheaf.stalk x) X.functionField a ∉ Set.range (algebraMap k X.functionField)) :
    ∃ g : X.presheaf.stalk x, g ≠ 0 ∧ g ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
      algebraMap (X.presheaf.stalk x) X.functionField g ∈ F := by
  letI := functionFieldAlgebra f
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  letI := Stacks.Algebraization.CurveThroughPoints.stalkAlgebra f x
  letI := Stacks.Algebraization.CurveThroughPoints.residueAlgebra f x
  have hfin : Module.Finite k (X.residueField x) :=
    AlgebraicGeometry.finite_residueField_over_field_of_isClosed k f x hx
  let ρ := Stacks.Algebraization.CurveThroughPoints.toResidueAlgHom f
    (specializes_rfl : x ⤳ x)
  set a' := algebraMap (X.presheaf.stalk x) X.functionField a with ha'
  -- the `k`-algebra map `𝒪_{X,x} → K(X)`
  let ψ : X.presheaf.stalk x →ₐ[k] X.functionField :=
    { algebraMap (X.presheaf.stalk x) X.functionField with
      commutes' := fun c => by
        change (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)).hom
            ((X.presheaf.germ ⊤ x (show x ∈ (⊤ : X.Opens) from trivial)).hom ((f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)))) =
          (X.presheaf.germ ⊤ (genericPoint X) (show genericPoint X ∈ (⊤ : X.Opens) from trivial)).hom
            (f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c))
        rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_stalkSpecializes] }
  have hψ : ∀ b, ψ b = algebraMap (X.presheaf.stalk x) X.functionField b := fun b => rfl
  have hā : IsAlgebraic k (ρ a) := Algebra.IsAlgebraic.isAlgebraic _
  set p := minpoly k (ρ a) with hp
  have hp0 : p ≠ 0 := minpoly.ne_zero hā.isIntegral
  have htr : Transcendental k a' := fun hal => hs (hX.algClosed _ hal)
  have hψg : ψ (Polynomial.aeval a p) = Polynomial.aeval a' p := by
    rw [← Polynomial.aeval_algHom_apply, hψ]
  have hne : Polynomial.aeval a' p ≠ 0 := by
    intro h
    exact hp0 ((transcendental_iff_injective.mp htr) (by rw [h, map_zero]))
  refine ⟨Polynomial.aeval a p, ?_, ?_, ?_⟩
  · intro h
    rw [h, map_zero] at hψg
    exact hne hψg.symm
  · have h0 : ρ (Polynomial.aeval a p) = 0 := by
      rw [← Polynomial.aeval_algHom_apply]
      exact minpoly.aeval k (ρ a)
    change (X.residue x).hom ((X.presheaf.stalkSpecializes _).hom (Polynomial.aeval a p)) = 0
      at h0
    simp only [TopCat.Presheaf.stalkSpecializes_refl] at h0
    exact (IsLocalRing.residue_eq_zero_iff _).mp h0
  · change ψ (Polynomial.aeval a p) ∈ F
    rw [hψg]
    have := Polynomial.aeval_subalgebra_coe p (s := F.toSubalgebra) (f := (⟨a', hsF⟩ : F.toSubalgebra))
    rw [← this]
    exact (Polynomial.aeval (⟨a', hsF⟩ : F.toSubalgebra) p).2

/-- **Cover.** Every closed point lies in the fibre of some vertical prime divisor. -/
theorem exists_vertical_mem_fibre (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) {x : X} (hx : IsClosed ({x} : Set X)) :
    ∃ y : CodimOne X, pVertical f F y ∧ x ∈ pFibre f F y := by
  letI := functionFieldAlgebra f
  obtain ⟨y0, hy0⟩ := exists_vertical hX F hF
  have hmem : ∀ (z : X) (g : X.functionField),
      g ∈ pRing f F z ↔ g ∈ F ∧ g ∈ Set.range (algebraMap (X.presheaf.stalk z) X.functionField) := by
    intro z g
    simp only [pRing, pencilRing, Subring.mem_inf, Subalgebra.mem_toSubring,
      IntermediateField.mem_toSubalgebra, RingHom.mem_range, Set.mem_range]
  by_cases h : ∃ s ∈ F, s ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField) ∧
      s ∉ Set.range (algebraMap k X.functionField)
  · obtain ⟨s, hsF, ⟨a, rfl⟩, hs⟩ := h
    obtain ⟨g, hg0, hgm, hgF⟩ := exists_mem_maximalIdeal_pencil hX F hx a hsF hs
    obtain ⟨y, hy1, hyx, hord⟩ := exists_prime_divisor_through (instNormal hX) x hg0 hgm
    have hgK : algebraMap (X.presheaf.stalk x) X.functionField g ≠ 0 := by simpa using hg0
    refine ⟨⟨y, hy1⟩, isVertical_of_ord_pos hX F hgF hgK hord, ?_⟩
    change pRing f F x ≤ pRing f F y
    intro h hh
    rw [hmem] at hh ⊢
    obtain ⟨hF', b, rfl⟩ := hh
    exact ⟨hF', (X.presheaf.stalkSpecializes hyx).hom b, algebraMap_stalkSpecializes hyx b⟩
  · push Not at h
    refine ⟨y0, hy0, ?_⟩
    change pRing f F x ≤ pRing f F y0.1
    intro g hg
    rw [hmem] at hg
    obtain ⟨c, rfl⟩ := h g hg.1 hg.2
    by_cases hc : algebraMap k X.functionField c = 0
    · rw [hc]; exact zero_mem _
    · exact (mem_pRing_iff hX F y0 hc).mpr ⟨F.algebraMap_mem c, by rw [ord_algebraMap_k hX c]⟩

end KLOS.Pcore

end
