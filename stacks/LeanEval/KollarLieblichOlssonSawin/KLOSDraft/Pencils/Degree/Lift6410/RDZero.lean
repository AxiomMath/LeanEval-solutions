module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Step.Curves

set_option maxSynthPendingDepth 3

/-!
# `Phi(D, c) = 0` for almost all `D` if `tDeg c = 0` (topological; book 6.4.2)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410.RD

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- If `tDeg c = 0` then `Phi (D, c) = 0` for almost all `D`. -/
theorem phi_zero_of_tDeg_zero (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (𝒟 : Set (Set (CodimOne X))) (B : Set X) (hB : IsTPencilWith 𝒟 B) (c : X) (hc : IsCurvePt c)
    (hcB : Disjoint (closure {c}) B) (h0 : tDeg 𝒟 c = 0) :
    ∃ Ex : Set 𝒟, Ex.Finite ∧ ∀ D : 𝒟, D ∉ Ex → Phi k f L D.1 c = 0 := by
  haveI := P648.Step.compactSpace_of_proper (f := f)
  haveI := hX.irreducible
  haveI : IsNoetherian X := isNoetherian_of_isProper_of_locallyOfFiniteType k f
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  have hsub : {D : 𝒟 | c ∈ tSupp D.1}.Subsingleton := by
    intro D1 h1 D2 h2
    by_contra hne
    have hne' : D1.1 ≠ D2.1 := fun h => hne (Subtype.ext h)
    have hcB' : c ∈ B := hB.inter_subset D1.1 D1.2 D2.1 D2.2 hne' ⟨h1, h2⟩
    exact Set.disjoint_left.mp hcB (subset_closure rfl) hcB'
  refine ⟨_, hsub.finite, fun D hD => ?_⟩
  have hcD : c ∉ tSupp D.1 := hD
  have hfin := P648.Step.finite_inter_tSupp hc (hB.finite_nonempty D.1 D.2).1 hcD
  have hle : (closure ({c} : Set X) ∩ tSupp D.1).encard ≤ tDeg 𝒟 c := by
    unfold tDeg
    refine le_trans ?_ (le_iSup₂ (f := fun D (_ : D ∈ 𝒟) =>
      if (closure ({c} : Set X) ∩ tSupp D).Finite
      then (closure ({c} : Set X) ∩ tSupp D).encard else 0) D.1 D.2)
    simp [hfin]
  rw [h0, nonpos_iff_eq_zero, Set.encard_eq_zero] at hle
  have hempty : interComps D.1 c = ∅ := by
    ext w
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hw
    have := hw.1.2 (subset_closure (Set.mem_singleton w))
    rw [hle] at this
    exact this
  unfold Phi
  rw [hempty]
  simp

end KLOS.Lift6410.RD

end
