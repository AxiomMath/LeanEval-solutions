module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Defs
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.JetsStalk
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.Glue1

set_option maxSynthPendingDepth 3

/-!
# Scheme-theoretic reduction for `L-8.8.4` (`iInter_wFamily`)

A morphism `j : S ⟶ X` factoring through `redSub W` for all `W` of a family `𝒲` of closed sets
factors through `redSub P` as soon as (i) every point outside the finite set `P` of closed points
misses some `W` (checked on closed points via the Jacobson property) and (ii) at each `p ∈ P` the
stalk ideals `(redIdeal W)_p` generate the maximal ideal.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace KLOS.Link.WF

variable {X : Scheme.{u}}

theorem stalk_mono {I J : X.IdealSheafData} (h : I ≤ J) (x : X) :
    IdealSheafData.stalk I x ≤ IdealSheafData.stalk J x := by
  obtain ⟨U, hU⟩ := Stacks.Divisors.exists_affineOpens_mem x
  rw [IdealSheafData.stalk_eq_map_germ I x U hU, IdealSheafData.stalk_eq_map_germ J x U hU]
  exact Ideal.map_mono ((Scheme.IdealSheafData.le_def.1 h) U)

theorem stalk_redIdeal_eq_top {W : Set X} (hW : IsClosed W) {x : X} (hx : x ∉ W) :
    IdealSheafData.stalk (redIdeal W) x = ⊤ := by
  by_contra hne
  have hle : IdealSheafData.stalk (redIdeal W) x ≤ maximalIdeal (X.presheaf.stalk x) :=
    le_maximalIdeal hne
  have := KLOS.Link.Res.BP1.bpGlue1_mem_support_of_stalk_le (redIdeal W) x hle
  apply hx
  unfold redIdeal at this
  have h2 : x ∈ ((Scheme.IdealSheafData.vanishingIdeal ⟨closure W, isClosed_closure⟩).support :
      Set X) := this
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h2
  simpa [hW.closure_eq] using h2

theorem exists_factor_redSub [JacobsonSpace X] (𝒲 : Set (Set X)) (hW : ∀ W ∈ 𝒲, IsClosed W)
    (P : Set X) (hPf : P.Finite) (hPc : ∀ x ∈ P, IsClosed {x})
    (hout : ∀ q : X, IsClosed {q} → q ∉ P → ∃ W ∈ 𝒲, q ∉ W)
    (hjet : ∀ p ∈ P, maximalIdeal (X.presheaf.stalk p) ≤
      ⨆ W ∈ 𝒲, IdealSheafData.stalk (redIdeal W) p)
    {S : Scheme.{u}} (j : S ⟶ X)
    (hj : ∀ W ∈ 𝒲, ∃ g : S ⟶ redSub W, g ≫ redSubι W = j) :
    ∃ g : S ⟶ redSub P, g ≫ redSubι P = j := by
  have hPcl : IsClosed P := by
    have : P = ⋃ x ∈ P, {x} := (Set.biUnion_of_singleton _).symm
    rw [this]
    exact hPf.isClosed_biUnion hPc
  have hWK : ∀ W ∈ 𝒲, redIdeal W ≤ j.ker := by
    intro W hW'
    obtain ⟨g, hg⟩ := hj W hW'
    have h1 : redIdeal W = (redSubι W).ker := (Scheme.IdealSheafData.ker_subschemeι _).symm
    rw [h1, ← hg]
    exact Scheme.Hom.le_ker_comp g (redSubι W)
  have hle : redIdeal P ≤ j.ker := by
    refine IdealSheafData.le_of_stalk_le _ _ fun x => ?_
    by_cases hx : x ∈ P
    · rw [KLOS.Link.Res.BP.bpJet_stalk_redIdeal P hPf hPc x hx]
      refine (hjet x hx).trans (iSup₂_le fun W hW' => ?_)
      exact stalk_mono (hWK W hW') x
    · have : ∃ W ∈ 𝒲, x ∉ W := by
        by_contra hcon
        push Not at hcon
        apply hx
        have hC : IsClosed (closure {x}) := isClosed_closure
        have hsub : closure {x} ∩ closedPoints X ⊆ P := by
          rintro q ⟨hqC, hqc⟩
          by_contra hqP
          obtain ⟨W, hW', hqW⟩ := hout q hqc hqP
          exact hqW ((closure_minimal (Set.singleton_subset_iff.2 (hcon W hW')) (hW W hW')) hqC)
        have h2 := JacobsonSpace.closure_inter_closedPoints_eq_closure hC.isLocallyClosed
        have h3 : closure {x} ⊆ P := by
          rw [← h2.trans hC.closure_eq]; exact closure_minimal hsub hPcl
        exact h3 (subset_closure rfl)
      obtain ⟨W, hW', hxW⟩ := this
      exact le_top.trans (((stalk_redIdeal_eq_top (hW W hW') hxW).ge).trans (stalk_mono (hWK W hW') x))
  have h2 : (redSubι P).ker ≤ j.ker := by
    have : (redSubι P).ker = redIdeal P := Scheme.IdealSheafData.ker_subschemeι _
    rw [this]; exact hle
  exact ⟨IsClosedImmersion.lift (redSubι P) j h2, IsClosedImmersion.lift_fac _ _ h2⟩

end KLOS.Link.WF

end
