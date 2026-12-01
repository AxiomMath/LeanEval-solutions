module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.SimProofs.Prescribed.Arith
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODTensor
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Basic

set_option maxSynthPendingDepth 3

/-!
# Sections of `(𝒪(A))^{⊗ n}` with prescribed zero set
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Classical

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- `(𝒪(A))^{⊗ n} ≅ 𝒪(n A)` (`tpow` is Stacks' `tensorPower`). -/
def tpowOdIso {A : Div X} (hA : A.IsLocPrincipal) (n : ℕ) :
    haveI := OD_isInvertibleModule hA
    tpow X (OD A) n ≅ OD (n • A) := by
  haveI := OD_isInvertibleModule hA
  exact (Stacks.PowerFamilyBridge.tensorPowerIsoTensorPow X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property (OD A) (n : ℤ)) ≪≫
    (OD_tensorPow hA n).some

/-- If `n A ~ c [x]` (`c ≥ 1`) there is a section of `(𝒪(A))^{⊗ n}` whose zero set is
`closure {x}`. -/
theorem exists_section_zeroSet {A : Div X} (hA : A.IsLocPrincipal) (n : ℕ) (x : CodimOne X)
    {c : ℕ} (hc : 1 ≤ c) (hl : LinEquiv X (n • A) (c • primeDiv x)) :
    haveI := OD_isInvertibleModule hA
    ∃ s : Γ(tpow X (OD A) n, ⊤), zeroSetOf (tpow X (OD A) n) s = closure {x.1} := by
  haveI := OD_isInvertibleModule hA
  obtain ⟨g, hg0, hg⟩ := hl
  have hnA : (n • A).IsLocPrincipal := hA.nsmul n
  haveI := OD_isInvertibleModule hnA
  have hdiv : divisorOf g⁻¹ + n • A = c • primeDiv x := by
    funext y
    have := hg y
    simp only [divisorOf, Pi.add_apply, Pi.sub_apply] at *
    rw [ord_inv hg0]
    omega
  have heff : Div.IsEffective (divisorOf g⁻¹ + n • A) := by
    rw [hdiv]
    intro y
    rw [Pi.smul_apply, primeDiv_apply]
    split_ifs <;> simp
  refine ⟨(tpowOdIso hA n).inv.app ⊤ (odSecOf g⁻¹ heff), ?_⟩
  unfold zeroSetOf
  refine (congrArg compl (Stacks.Ample.nonvanishingLocus_congr (tpowOdIso hA n).symm
    (odSecOf g⁻¹ heff))).trans ?_
  have key : ∀ z, z ∈ Stacks.Ample.nonvanishingLocus (OD (n • A)) (odSecOf g⁻¹ heff) ↔
      z ∉ Div.supp (c • primeDiv x) := by
    intro z
    have := mem_nonvanishingLocus_od_iff hnA (odSecOf g⁻¹ heff) (inv_ne_zero hg0) z
    rw [odSecVal_odSecOf, hdiv] at this
    exact this
  rw [← supp_nsmul_primeDiv x hc]
  ext z
  simp only [Set.mem_compl_iff, key, not_not]

end KLOS.Lsim

end
