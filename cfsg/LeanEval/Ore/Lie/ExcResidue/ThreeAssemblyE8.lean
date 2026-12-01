module

public import LeanEval.Ore.Lie.ExcResidue.ThreeFpfE8
public import LeanEval.Ore.Lie.ExcResidue.ThreeCoverE8
public import LeanEval.Ore.Lie.ExcResidue.TorusPiDiagE8
public import LeanEval.Ore.Lie.ExcResidue.RGAssemblyVD
public import LeanEval.Ore.Lie.ExcResidue.BitFinal
public import LeanEval.Ore.Lie.ExcResidue.TwoAssembly
public import LeanEval.Ore.Lie.ExcSmall.RoutePFinal

/-! `E8(3)`: Ore for `AdjointQuotient E8 𝔽₃` from the RG assembly and the `q = 3` square bit. -/

public section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue.ThreeData CFSG.LeanEval.Ore.ExcResidue.TwoData
  CFSG.TauCetiBridge.BigCell CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

theorem hwx_E8 : ∀ i : Fin 7, nWord Tag.E8 (ZMod 3) wE8 * xUnit Tag.E8 (ZMod 3) (nodeE8 i) 1 *
    (nWord Tag.E8 (ZMod 3) wE8)⁻¹ = xUnit Tag.E8 (ZMod 3) (nodeE8 (Fin.rev i)) 1 := by
  intro i
  rw [← pinnedX_single, nWord_conj_pinnedX_signed wE8 (isRoot_single Tag.E8 (nodeE8 i)) 1,
    wimg_x8 i, wsgn_x8 i, pinnedX_single]
  simp

theorem hwy_E8 : ∀ i : Fin 7, nWord Tag.E8 (ZMod 3) wE8 * yUnit Tag.E8 (ZMod 3) (nodeE8 i) 1 *
    (nWord Tag.E8 (ZMod 3) wE8)⁻¹ = yUnit Tag.E8 (ZMod 3) (nodeE8 (Fin.rev i)) 1 := by
  intro i
  rw [← pinnedX_neg_single, nWord_conj_pinnedX_signed wE8 (isRoot_neg_single Tag.E8 (nodeE8 i)) 1,
    wimg_y8 i, wsgn_y8 i, pinnedX_neg_single]
  simp

theorem invCartanRowFact_E8 : InvCartanRow Tag.E8 ⟨1, by decide⟩ e8Row := fun i => e8Row_cartan i

/-- From a big-cell matrix with torus coordinates `a`: a `v * rootDiagUnit a * u` decomposition. -/
theorem vtu_of_bigCellMat {τ : Tag} {K : Type} [Field K] {g : ModGL τ K}
    (cm cp : Fin (nPos τ) → K) (a : Fin τ.rank → Kˣ)
    (h : bigCellMat cm a cp = natMat τ K (g : Module.End K (RootModule τ K))) :
    ∃ v ∈ negUnipotent τ K, ∃ u ∈ posUnipotent τ K, g = v * rootDiagUnit τ a * u := by
  refine ⟨_, conj_mem_negUnipotent (uProd_mem_posUnipotent cm), _, uProd_mem_posUnipotent cp, ?_⟩
  apply Units.ext
  apply (natMat τ K).injective
  rw [← h, bigCellMat]
  simp [Units.val_mul, natMat_rootDiagUnit]

theorem e8_three_adjointQuotient :
    commutatorSet (AdjointQuotient Tag.E8 (ZMod 3)) = Set.univ := by
  classical
  obtain ⟨ε, π, hπ, hx', hy'⟩ := path_hom_ct_norm (K := ZMod 3) (τ := Tag.E8) (node := nodeE8)
    isPath_E8 pathRootsOK_E8 (Or.inr commConstBound_E8)
  have hx : ∀ i : Fin 7, π (tU (ZMod 3) 7 i) = xUnit Tag.E8 (ZMod 3) (nodeE8 i) 1 := fun i => hx' i 1
  have hy : ∀ i : Fin 7, π (tD (ZMod 3) 7 i) = yUnit Tag.E8 (ZMod 3) (nodeE8 i) 1 := fun i => hy' i 1
  have hmem : ∀ A : Matrix.SpecialLinearGroup (Fin 8) (ZMod 3), π A ∈ adjointGroup Tag.E8 (ZMod 3) :=
    fun A => parabolicLevi_le_adjointGroup Tag.E8 (ZMod 3) _ (path_hom_mem_levi isPath_E8 hπ A)
  ext gbar
  simp only [Set.mem_univ, iff_true]
  induction gbar using QuotientGroup.induction_on with
  | H g =>
  by_cases hgc : g ∈ Subgroup.center (adjointGroup Tag.E8 (ZMod 3))
  · refine ⟨1, 1, ?_⟩
    have : (QuotientGroup.mk g : AdjointQuotient Tag.E8 (ZMod 3)) = 1 :=
      (QuotientGroup.eq_one_iff g).2 hgc
    rw [this]; simp
  · obtain ⟨k, cm, cp, a, hbig, hsq⟩ := exists_conj_cell_sq_E6E8 (τ := Tag.E8) (K := ZMod 3)
      (Or.inr rfl) (by simp) ⟨1, by decide⟩ e8Row invCartanRowFact_E8 g hgc
    obtain ⟨v, hv, u, hu, hvu⟩ := vtu_of_bigCellMat (g := ((k * g * k⁻¹ : adjointGroup Tag.E8 (ZMod 3)) :
      ModGL Tag.E8 (ZMod 3))) cm cp a hbig
    obtain ⟨D, -, hD⟩ := torus_sq_le_pi_diag_E8 hπ hx' hy' invCartanRowFact_E8 a hsq
    have hgauss : ∃ k : adjointGroup Tag.E8 (ZMod 3), ∃ v ∈ negUnipotent Tag.E8 (ZMod 3),
        ∃ D : Matrix.SpecialLinearGroup (Fin 8) (ZMod 3), ∃ u ∈ posUnipotent Tag.E8 (ZMod 3),
        ((k * g * k⁻¹ : adjointGroup Tag.E8 (ZMod 3)) : ModGL Tag.E8 (ZMod 3)) = v * π D * u :=
      ⟨k, v, hv, D, u, hu, by rw [hD]; exact hvu⟩
    obtain ⟨ω, hω⟩ := exists_inverting_odd hx hy hmem wE8 hwx_E8 hwy_E8 lS8
      (twProd (ZMod 3) 7 lR8) srf_S8
    have hcomm := rg_mem_commutatorSet_vD isPath_E8 pathRootsOK_E8 hπ (lw (ZMod 3) 7 lS8) ω hω
      (fpf_E8_F3 hx hy).1 (fpf_E8_F3 hx hy).2 cov_E8_F3 g hgauss
    obtain ⟨a', b', hab⟩ := mem_commutatorSet_iff.1 hcomm
    refine ⟨QuotientGroup.mk a', QuotientGroup.mk b', ?_⟩
    rw [← hab]
    simp [commutatorElement_def]

end CFSG.LeanEval.Ore.ExcResidue
