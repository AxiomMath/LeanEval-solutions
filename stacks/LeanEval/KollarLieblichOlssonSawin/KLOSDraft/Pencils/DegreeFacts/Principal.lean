module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.DegreeFacts.Pos
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicSectionIndependence
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.CurveDeltaDimension

set_option maxSynthPendingDepth 3

/-!
# The degree of a principal divisor is zero

`∑_y ord_y(g) · deg_L(D_y) = 0`: the cycle `∑ ord_y(g) [D_y]` is rationally equivalent to zero
(Stacks 02RW, `isRationallyEquivalentToZero_of_eq_principalCycle`), and the degree `capDegree` of
the iterated first Chern class cap descends to the Chow group (Stacks 0BFI).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow

universe u

open KLOS

namespace KLOS.DegFacts

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem sum_ord_mul_degree_eq_zero' [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (hX : NPVar X k f) (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (g : X.functionField) :
    ∑ᶠ y : CodimOne X, X.ord g y.1 * degree k f d L y = 0 := by
  haveI := hX.irreducible
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  by_cases hg : g = 0
  · subst hg
    simp
  set C := fieldChowSituation k with hC
  have hfin : (Function.support (X.ord g)).Finite := by
    haveI := compactSpace_of_isProjectiveHom hX.proj
    choose U hU hUfin using locallyFiniteSupport_ord X g
    obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => hU x)
    refine (t.finite_toSet.biUnion fun x _ => hUfin x).subset ?_
    intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ z))
    exact Set.mem_iUnion₂.2 ⟨x, hx, hzx, hz⟩
  have hfinY : {y : CodimOne X | X.ord g y.1 ≠ 0}.Finite :=
    hfin.preimage Subtype.val_injective.injOn
  have hdimY : ∀ y : CodimOne X,
      topologicalKrullDim (integralComponentAt y.1).subscheme = (d : WithBot ℕ∞) := by
    intro y
    rw [dim_integralComponentAt, height_codimOne (f := f) d hdX y.1 y.2]
    rfl
  have hDelta : ∀ y : CodimOne X,
      schemeDeltaDimension C ((integralComponentAt y.1).subschemeι ≫ f) = (((d : ℕ) : ℤ) : EInt) :=
    fun y => by
      haveI := isIntegral_integralComponentAt y.1
      exact schemeDeltaDimension_fieldChowSituation_eq_of_topologicalKrullDim_eq
        ((integralComponentAt y.1).subschemeι ≫ f) (hdimY y)
  let c : CodimOne X → CycleGroup C f (d : ℤ) := fun y =>
    cycleAssociatedToClosedSubscheme C f (integralComponentAt y.1).subschemeι (d : ℤ)
  have hc : ∀ (y : CodimOne X) (z : X), (c y).1 z = if z = y.1 then 1 else 0 := by
    intro y z
    have hgen := genericPointOf_integralComponentAt y.1
    split_ifs with h
    · rw [h]
      have := cycleAssociatedToClosedSubscheme_integral_apply C f (integralComponentAt y.1)
        (isIntegral_integralComponentAt y.1) (hDelta y)
      rwa [hgen] at this
    · exact cycleAssociatedToClosedSubscheme_integral_apply_of_ne C f (integralComponentAt y.1)
        (isIntegral_integralComponentAt y.1) (d : ℤ) (by rwa [hgen])
  set S := hfinY.toFinset with hS
  let α : CycleGroup C f (d : ℤ) := ∑ y ∈ S, (X.ord g y.1) • c y
  have hα : (α : AlgebraicCycle X ℤ) = principalCycle X g := by
    apply Function.locallyFinsuppWithin.ext
    intro z
    have hcoe : (α : AlgebraicCycle X ℤ) z = ∑ y ∈ S, X.ord g y.1 * (c y).1 z := by
      simp [α]
    rw [hcoe]
    simp only [hc]
    by_cases hz : coheight z = 1
    · rw [show (principalCycle X g) z = X.ord g z from rfl]
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (⟨z, hz⟩ : CodimOne X)]
      · simp
      · intro y _ hy
        have : z ≠ y.1 := fun h => hy (Subtype.ext h.symm)
        simp [this]
      · intro hnot
        have : X.ord g z = 0 := by
          by_contra hne
          exact hnot (by simpa [hS] using hne)
        simp [this]
    · rw [show (principalCycle X g) z = X.ord g z from rfl, X.ord_eq_zero_of_coheight_neq_one hz g]
      refine Finset.sum_eq_zero fun y _ => ?_
      have : z ≠ y.1 := fun h => hz (h ▸ y.2)
      simp [this]
  have hk : schemeDeltaDimension C f = (((d : ℤ) + 1 : ℤ) : EInt) := by
    have := schemeDeltaDimension_fieldChowSituation_eq_of_topologicalKrullDim_eq (k := k)
      f hdX
    simpa using this
  have hmem : α ∈ rationalEquivalences C f (d : ℤ) :=
    isRationallyEquivalentToZero_of_eq_principalCycle C f hk hg α hα
  have hzero : QuotientAddGroup.mk' (rationalEquivalences C f (d : ℤ)) α = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 hmem
  have h0 := congrArg (capDegree k f (fun _ : Fin d => L)) hzero
  rw [map_zero] at h0
  have hterm : ∀ y : CodimOne X,
      capDegree k f (fun _ : Fin d => L) (QuotientAddGroup.mk' (rationalEquivalences C f (d : ℤ))
        (c y)) = degree k f d L y := by
    intro y
    have hle : topologicalKrullDim (primeDivisorOf y).idealSheaf.subscheme ≤ d :=
      (hdimY y).le
    unfold degree
    rw [dif_pos hle]
    exact (intersectionNumber_eq_capDegree_of_le k d f
      (primeDivisorOf y).idealSheaf.subschemeι hle (fun _ => L)).symm
  rw [map_sum, map_sum] at h0
  simp only [map_zsmul, hterm, smul_eq_mul] at h0
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · exact h0
  · intro y hy
    simp only [Function.mem_support] at hy
    simp [hS]
    exact left_ne_zero_of_mul hy