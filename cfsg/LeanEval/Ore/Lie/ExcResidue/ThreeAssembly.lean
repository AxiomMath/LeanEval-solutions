module

public import LeanEval.Ore.Lie.ExcResidue.ThreePending
public import LeanEval.Ore.Lie.ExcResidue.ThreeCover
public import LeanEval.Ore.Lie.ExcResidue.RGAssemblyVtu
public import LeanEval.Ore.Lie.ExcResidue.TorusPiDiag
public import LeanEval.Ore.Lie.ExcResidue.GaussTwo
public import LeanEval.Ore.Lie.ExcResidue.TwoAssembly
public import LeanEval.Ore.Lie.ExcSmall.RoutePFinal

/-! `E7(3)`: Ore for `AdjointQuotient E7 𝔽₃` from the RG assembly with a torus part. -/

public section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue.ThreeData CFSG.LeanEval.Ore.ExcResidue.TwoData

theorem hwx_E7 : ∀ i : Fin 6, nWord Tag.E7 (ZMod 3) wE7 * xUnit Tag.E7 (ZMod 3) (nodeE7 i) 1 *
    (nWord Tag.E7 (ZMod 3) wE7)⁻¹ = xUnit Tag.E7 (ZMod 3) (nodeE7 (Fin.rev i)) 1 := by
  intro i
  rw [← pinnedX_single, nWord_conj_pinnedX_signed wE7 (isRoot_single Tag.E7 (nodeE7 i)) 1,
    wimg_x i, wsgn_x i, pinnedX_single]
  simp

theorem hwy_E7 : ∀ i : Fin 6, nWord Tag.E7 (ZMod 3) wE7 * yUnit Tag.E7 (ZMod 3) (nodeE7 i) 1 *
    (nWord Tag.E7 (ZMod 3) wE7)⁻¹ = yUnit Tag.E7 (ZMod 3) (nodeE7 (Fin.rev i)) 1 := by
  intro i
  rw [← pinnedX_neg_single, nWord_conj_pinnedX_signed wE7 (isRoot_neg_single Tag.E7 (nodeE7 i)) 1,
    wimg_y i, wsgn_y i, pinnedX_neg_single]
  simp

theorem e7_three_adjointQuotient :
    commutatorSet (AdjointQuotient Tag.E7 (ZMod 3)) = Set.univ := by
  classical
  obtain ⟨ε, π, hπ, hx', hy'⟩ := path_hom_ct_norm (K := ZMod 3) (τ := Tag.E7) (node := nodeE7)
    isPath_E7 pathRootsOK_E7 (Or.inr commConstBound_E7)
  have hx : ∀ i : Fin 6, π (tU (ZMod 3) 6 i) = xUnit Tag.E7 (ZMod 3) (nodeE7 i) 1 := fun i => hx' i 1
  have hy : ∀ i : Fin 6, π (tD (ZMod 3) 6 i) = yUnit Tag.E7 (ZMod 3) (nodeE7 i) 1 := fun i => hy' i 1
  have hmem : ∀ A : Matrix.SpecialLinearGroup (Fin 7) (ZMod 3), π A ∈ adjointGroup Tag.E7 (ZMod 3) :=
    fun A => parabolicLevi_le_adjointGroup Tag.E7 (ZMod 3) _ (path_hom_mem_levi isPath_E7 hπ A)
  ext gbar
  simp only [Set.mem_univ, iff_true]
  induction gbar using QuotientGroup.induction_on with
  | H g =>
  by_cases hgc : g ∈ Subgroup.center (adjointGroup Tag.E7 (ZMod 3))
  · refine ⟨1, 1, ?_⟩
    have : (QuotientGroup.mk g : AdjointQuotient Tag.E7 (ZMod 3)) = 1 :=
      (QuotientGroup.eq_one_iff g).2 hgc
    rw [this]; simp
  · have hgauss := gauss_step1_vtu (τ := Tag.E7) (K := ZMod 3) g hgc
    obtain ⟨ω, hω⟩ := exists_inverting_odd hx hy hmem wE7 hwx_E7 hwy_E7 lS7
      (twProd (ZMod 3) 6 lR7) srf_S7
    have hcomm := rg_mem_commutatorSet_vtu isPath_E7 pathRootsOK_E7 hπ (lw (ZMod 3) 6 lS7) ω hω
      (fpf_E7_F3 hx hy).1 (fpf_E7_F3 hx hy).2 cov_E7_F3
      (fun t ht => by
        obtain ⟨D, -, hD⟩ := torus_le_pi_diag_E7 hπ hx' hy' t ht
        exact ⟨D, hD⟩) g hgauss
    obtain ⟨a', b', hab⟩ := mem_commutatorSet_iff.1 hcomm
    refine ⟨QuotientGroup.mk a', QuotientGroup.mk b', ?_⟩
    rw [← hab]
    simp [commutatorElement_def]

end CFSG.LeanEval.Ore.ExcResidue
