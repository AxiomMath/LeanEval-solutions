module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.ChowBridge.Whitney
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.ChowBridge.ZeroScheme
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.RiemannRochZeroScheme

set_option maxSynthPendingDepth 3

/-!
# `c₁(N_1) ∩ ⋯ ∩ c₁(N_d) ∩ [Z]_d = [Z(s)]_0`

Stacks 0FA9 on `Z` for the filtered sum `⊕ N_j` and Whitney.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Chow

universe u

namespace KLOS.CoreProof.ChowBridge

attribute [local instance] AlgebraicGeometry.isInvertible_sheaf_of_presheaf

theorem list_ofFn_rev_reverse {α : Type*} {d : ℕ} (f : Fin d → α) :
    (List.ofFn fun j : Fin d => f j.rev).reverse = List.ofFn f := by
  refine List.ext_getElem (by simp) fun n h1 h2 => ?_
  simp [List.getElem_reverse]
  have : n < d := by simpa using h2
  congr 1
  ext
  simp only [Fin.val_rev]
  omega

theorem iteratedFirstChernCap_fundamental_eq (k : Type u) [Field k] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (.of k)) [IsProper g] (d : ℕ) (hd : topologicalKrullDim Z ≤ (d : WithBot ℕ∞))
    (N : Fin d → Z.Modules)
    [∀ j, SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 (N j)]
    (s : ∀ j, Γ(N j, ⊤)) (D : Z.IdealSheafData)
    (hD : D = ⨆ j, zeroSchemeOfSection Z (N j) (s j))
    (h0 : topologicalKrullDim D.subscheme ≤ 0)
    (hreg : ∀ z : Z, z ∈ D.support →
      ∃ rs : List (Z.presheaf.stalk z), rs.length = d ∧
        RingTheory.Sequence.IsRegular (Z.presheaf.stalk z) rs ∧
        Ideal.ofList rs = IdealSheafData.stalk D z) :
    iteratedFirstChernCap k g N
        (QuotientAddGroup.mk' (rationalEquivalences (fieldChowSituation k) g (d : ℤ))
          (cycleAssociatedToClosedSubscheme (fieldChowSituation k) g (𝟙 Z) (d : ℤ))) =
      QuotientAddGroup.mk' (rationalEquivalences (fieldChowSituation k) g 0)
        (cycleAssociatedToClosedSubscheme (fieldChowSituation k) g D.subschemeι 0) := by
  obtain ⟨E, hE, σ, hq, hz⟩ := exists_filtered_sum (X := Z) d N s
  have hDD : zeroSchemeOfSection Z E σ = D := hz.trans hD.symm
  subst hDD
  have hX : schemeDeltaDimension (fieldChowSituation k) g ≤ ((d : ℤ) : EInt) := by
    have := schemeDeltaDimension_fieldChowSituation_le_of_topologicalKrullDim_le k g (𝟙 Z) d hd
    simpa using this
  have hZ : schemeDeltaDimension (fieldChowSituation k)
      ((zeroSchemeOfSection Z E σ).subschemeι ≫ g) ≤
        (((d : ℤ) - (d : ℤ) : ℤ) : EInt) := by
    have := schemeDeltaDimension_fieldChowSituation_le_of_topologicalKrullDim_le k g
      (zeroSchemeOfSection Z E σ).subschemeι 0 h0
    simpa using this
  have hreg' : IsRegularSequenceOnZeroScheme (fieldChowSituation k) g E σ d ((d : ℤ) - d) := by
    intro ξ _
    obtain ⟨rs, hl, hr, hi⟩ := hreg ((zeroSchemeOfSection Z E σ).subschemeι ξ.1) (by
      rw [← SetLike.mem_coe, ← Scheme.IdealSheafData.range_subschemeι]; exact ⟨ξ.1, rfl⟩)
    exact ⟨rs, hl, hr, hi.trans (ker_stalkMap_subschemeι_eq_stalk _ ξ.1).symm⟩
  have main := chernCap_cap_fundamentalCycle_eq_zeroScheme (fieldChowSituation k) g E d σ d
    hX hZ hreg'
  haveI := hE
  have W := chernCap_last_heq_iteratedChernCap (fieldChowSituation k) g d E (fun i => N i.rev) hq
    (d : ℤ) (QuotientAddGroup.mk' (rationalEquivalences (fieldChowSituation k) g (d : ℤ))
          (cycleAssociatedToClosedSubscheme (fieldChowSituation k) g (𝟙 Z) (d : ℤ)))
  have hl : (List.ofFn fun j : Fin d => invCap (fieldChowSituation k) g (N j.rev)).reverse =
      List.ofFn fun j => invCap (fieldChowSituation k) g (N j) :=
    list_ofFn_rev_reverse (fun j => invCap (fieldChowSituation k) g (N j))
  refine eq_of_heq ?_
  simp only [iteratedFirstChernCap, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  refine HEq.trans ?_ (mk_cycleAssociatedToClosedSubscheme_heq (fieldChowSituation k) g
    (zeroSchemeOfSection Z E σ).subschemeι (show (d : ℤ) - d = 0 by simp))
  refine HEq.trans ?_ (heq_of_eq main)
  refine HEq.trans ?_ W.symm
  set y0 := QuotientAddGroup.mk' (rationalEquivalences (fieldChowSituation k) g (d : ℤ))
          (cycleAssociatedToClosedSubscheme (fieldChowSituation k) g (𝟙 Z) (d : ℤ)) with hy0
  refine (iteratedChernCapOnChow_heq_of_eq (fieldChowSituation k) g hl.symm 0
    (castHEq (fieldChowSituation k) g (by simp) (by simp) y0)).trans ?_
  exact iteratedChernCapOnChow_heq (fieldChowSituation k) g _ (by simp)
    (castHEq (fieldChowSituation k) g (by simp) (by simp) y0)

end KLOS.CoreProof.ChowBridge

end
