module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.RR.Formula
public import StacksFrontier.AlgebraicGeometry.AmpleSectionConnected.NegativeTwist
public import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic

set_option maxSynthPendingDepth 3

/-!
# Serre duality for the Euler characteristic of invertible sheaves on a regular proper surface

`hⁱ(ω ⊗ F^∨) = h^{2-i}(F)`, hence `χ(F) = χ(F^{-1} ⊗ ω)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Opposite

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace KLOS.Descent.Lnt.G3

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]
  [IsIntegral X] [IsNoetherian X]

theorem hh_dual_eq (hreg : IsRegular X) (hdim : topologicalKrullDim X = 2)
    (F : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 F] (i j : ℕ)
    (hij : i + j = 2) :
    HI.hh f (Stacks.Duality.tensorModule (Stacks.Duality.dualizingModule f)
      (Stacks.Duality.dualModule F)) i = HI.hh f F j := by
  have hCM := AlgebraicGeometry.isCohenMacaulay_of_isRegular hreg
  have hE : SheafOfModules.IsFiniteLocallyFree.{u, u, u} F :=
    haveI := Stacks.SheafRankOne.isFiniteLocallyFreeOfRank_one_of_isInvertible_scheme X F
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree F 1
  have hperf := Stacks.Duality.serrePairing_isPerfPair f hCM HI.equidimensional_of_integral 2
    (by rw [hdim]; rfl) F hE i j (by exact_mod_cast hij)
  have : F.IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X F
  have hfd := Stacks.Duality.finiteDimensional_sheafCohomology f F j
  have hb := hperf.bijective_left
  have e1 := LinearEquiv.ofBijective _ hb
  have h1 : Module.finrank k (Stacks.Duality.sheafCohomology f
      (Stacks.Duality.tensorModule (Stacks.Duality.dualizingModule f)
        (Stacks.Duality.dualModule F)) i) =
      Module.finrank k (Stacks.Duality.sheafCohomology f F j) := by
    rw [e1.finrank_eq]
    exact Subspace.dual_finrank_eq
  obtain ⟨a⟩ := HI.nonempty_linearEquiv_cohomology f F j
  obtain ⟨c⟩ := HI.nonempty_linearEquiv_cohomology f
    (Stacks.Duality.tensorModule (Stacks.Duality.dualizingModule f) (Stacks.Duality.dualModule F)) i
  unfold HI.hh
  rw [a.finrank_eq, ← h1, c.finrank_eq]


theorem chiInv_serre (hreg : IsRegular X) (hdim : topologicalKrullDim X = 2)
    (ω : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 ω]
    (hω : ω = Stacks.Duality.dualizingModule f)
    (F : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 F] :
    HodgeRR.chiInv f F = HodgeRR.chiInv f ((HodgeRR.tpow F (-1)).tensorObj ω) := by
  subst hω
  have hd := hdim.le
  let e : (HodgeRR.tpow F (-1)).tensorObj (Stacks.Duality.dualizingModule f) ≅
      Stacks.Duality.tensorModule (Stacks.Duality.dualizingModule f) (Stacks.Duality.dualModule F) :=
    Stacks.SheafOfModules.Invertible.tensorProductBraiding X.presheaf X.ringCatSheaf.2 _ _ ≪≫
      Stacks.SheafOfModules.Invertible.tensorProductIso X.presheaf X.ringCatSheaf.2 (Iso.refl _)
        (Stacks.AmpleSectionConnected.dualIsoTensorPowerNegOne F).symm
  rw [HodgeRR.chiInv_eq_sum f hd, HodgeRR.chiInv_eq_sum f hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have hc : ∀ i, i ≤ 2 → Module.finrank k (cohomologyOverField k f ((HodgeRR.tpow F (-1)).tensorObj
      (Stacks.Duality.dualizingModule f)) i) =
      Module.finrank k (cohomologyOverField k f F (2 - i)) := fun i hi => by
    rw [finrank_cohomologyOverField_eq_of_iso k f e i]
    exact hh_dual_eq f hreg hdim F i (2 - i) (by omega)
  rw [hc 0 (by norm_num), hc 1 (by norm_num), hc 2 (by norm_num)]
  norm_num
  ring

end KLOS.Descent.Lnt.G3
end
