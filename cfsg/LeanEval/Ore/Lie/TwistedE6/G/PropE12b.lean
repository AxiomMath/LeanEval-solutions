module

public import LeanEval.Ore.Lie.TwistedE6.G.PropE12a
public import LeanEval.Ore.Lie.TwistedE6.G.PropCoord
public import CFSG.LieType.Chevalley.SimplyLacedCommutation

/-!
# ²E₆ I3(C), double edge `1 – 2`, layer (b): the H1 statements
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.TauCetiBridge.BigCell CFSG.ClassicalInvolution.ModelFacts
  CFSG.LieType.Steinberg.Adjoint

open CFSG.LeanEval.Ore.Chev (Fjk AdjRoot idxH idxNeg idxNegPair eRow rootVec_inl_apply Ay Fmat Emat Ymat
  Xmat Ecoord)

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- `Φ` of direction A (`j = 2` new, `j = 1` existing). -/
@[expose] def PhiA (U : fixedGroup k θ) : k := Fjk Tag.E6 k (nd 3) (nd 2) (psiAd U)

/-- `Φ` of direction B (`j = 1` new, `j = 2` existing). -/
@[expose] def PhiB (U : fixedGroup k θ) : k := Fjk Tag.E6 k (nd 2) (nd 3) (psiAd U)

theorem H1_A : ∃ N : k, N ≠ 0 ∧ ∀ (U : fixedGroup k θ) (a s : fixedFieldE6 θ) (b : k),
    CFSG.LeanEval.Ore.Chev.Coord Tag.E6 k (nd 2) (psiAd U) b →
      PhiA (xx hθ ⟨2, by decide⟩ a * U * xx hθ ⟨2, by decide⟩ (-s)) = PhiA U + (a : k) * N * b := by
  obtain ⟨N, hN, hF⟩ := CFSG.LeanEval.Ore.Chev.Fjk_xconj (hUE6 (k := k))
    (j := nd 3) (k := nd 2) (by decide) adjRoot_32
  refine ⟨N, hN, fun U a s b hb => ?_⟩
  unfold PhiA
  rw [map_mul, map_mul, psiAd_xx_2 hθ (h0 := by decide), psiAd_xx_2 hθ (h0 := by decide)]
  have := hF (psiAd U) (a : k) (s : k) b hb
  simpa using this

theorem natMat_xfix_right_B (c : k) (W : ModGL Tag.E6 k) :
    natMat Tag.E6 k ((W * xUnit Tag.E6 k (nd 4) c : ModGL Tag.E6 k) : Module.End k (RootModule Tag.E6 k))
        (idxH (nd 2)) (idxNegPair (nd 2) (nd 3) adjRoot_23) =
      natMat Tag.E6 k (W : Module.End k (RootModule Tag.E6 k))
        (idxH (nd 2)) (idxNegPair (nd 2) (nd 3) adjRoot_23) := by
  unfold idxH idxNegPair
  rw [eRow, natMat_apply_posEquiv, natMat_apply_posEquiv, Units.val_mul, Module.End.mul_apply, coe_xUnit]
  have hγ := IsRoot.neg adjRoot_23
  have h34 : (nd 3 : Fin Tag.E6.rank) ≠ nd 4 := by decide
  have h24 : (nd 2 : Fin Tag.E6.rank) ≠ nd 4 := by decide
  have h32 : (nd 3 : Fin Tag.E6.rank) ≠ nd 2 := by decide
  have key : xOp Tag.E6 k (nd 4) c (Finsupp.single (Sum.inr ⟨-(Pi.single (nd 2) 1 + Pi.single (nd 3) 1), hγ⟩) 1) =
      Finsupp.single (Sum.inr ⟨-(Pi.single (nd 2) 1 + Pi.single (nd 3) 1), hγ⟩) 1 := by
    refine xOp_fix_root' c hγ ?_ ?_ ?_
    · intro h
      have := congrFun h (nd 3)
      simp [Pi.single_apply, h34, h24, h34.symm, h24.symm, h32, h32.symm] at this
    · intro h
      have := congrFun h (nd 3)
      simp [Pi.single_apply, h34, h24, h34.symm, h24.symm, h32, h32.symm] at this
    · intro h
      have : (-(Pi.single (nd 2) 1 + Pi.single (nd 3) 1) + Pi.single (nd 4) 1 : Fin Tag.E6.rank → ℤ) ∈
          rootFinset Tag.E6 := mem_rootFinset.2 h
      revert this
      decide +kernel
  rw [key]

theorem natMat_xfix_left_B (c : k) (W : ModGL Tag.E6 k) :
    natMat Tag.E6 k ((xUnit Tag.E6 k (nd 4) c * W : ModGL Tag.E6 k) : Module.End k (RootModule Tag.E6 k))
        (idxH (nd 2)) (idxNegPair (nd 2) (nd 3) adjRoot_23) =
      natMat Tag.E6 k (W : Module.End k (RootModule Tag.E6 k))
        (idxH (nd 2)) (idxNegPair (nd 2) (nd 3) adjRoot_23) := by
  have hne : (nd 2 : Fin Tag.E6.rank) ≠ nd 4 := by decide
  unfold idxH idxNegPair
  rw [eRow, natMat_apply_posEquiv, natMat_apply_posEquiv, Units.val_mul, Module.End.mul_apply, coe_xUnit,
    xOp_apply_inl_ne' hne]

theorem Fjk_B_xfix_left (c : k) (W : ModGL Tag.E6 k) :
    Fjk Tag.E6 k (nd 2) (nd 3) (xUnit Tag.E6 k (nd 4) c * W) = Fjk Tag.E6 k (nd 2) (nd 3) W := by
  unfold Fjk; rw [dif_pos adjRoot_23, dif_pos adjRoot_23]; exact natMat_xfix_left_B c W

theorem Fjk_B_xfix_right (c : k) (W : ModGL Tag.E6 k) :
    Fjk Tag.E6 k (nd 2) (nd 3) (W * xUnit Tag.E6 k (nd 4) c) = Fjk Tag.E6 k (nd 2) (nd 3) W := by
  unfold Fjk; rw [dif_pos adjRoot_23, dif_pos adjRoot_23]; exact natMat_xfix_right_B c W

theorem iform_single_cartan_zero {p q : Fin Tag.E6.rank} (h : Tag.E6.cartan p q = 0) :
    iform (Pi.single p 1 : Fin Tag.E6.rank → ℤ) (Pi.single q 1) = 0 := by
  rw [iform_single_left]
  have : ∑ j, Tag.E6.cartan p j * (Pi.single q 1 : Fin Tag.E6.rank → ℤ) j = Tag.E6.cartan p q := by
    rw [Finset.sum_eq_single q (fun l _ hl => by rw [Pi.single_eq_of_ne hl, mul_zero])
      (fun h => absurd (Finset.mem_univ q) h), Pi.single_eq_same, mul_one]
  rw [this, h, mul_zero]

theorem xUnit_commute_24 (c d : k) : Commute (xUnit Tag.E6 k (nd 2) c) (xUnit Tag.E6 k (nd 4) d) :=
  (simply_laced_orthogonal_root_commutation Tag.E6 (Or.inr (Or.inl rfl))).2 k (Pi.single (nd 2) 1)
    (Pi.single (nd 4) 1) (isRoot_single Tag.E6 (nd 2)) (isRoot_single Tag.E6 (nd 4))
    (by rw [dotProduct_mulVec_eq_iform]; exact iform_single_cartan_zero (by decide))
    (xUnit Tag.E6 k (nd 2) c) (mem_rootSubgroup.2 ⟨c, pinnedX_single Tag.E6 k (nd 2) c⟩)
    (xUnit Tag.E6 k (nd 4) d) (mem_rootSubgroup.2 ⟨d, pinnedX_single Tag.E6 k (nd 4) d⟩)

theorem H1_B : ∃ N : k, N ≠ 0 ∧ ∀ (U : fixedGroup k θ) (a s : k) (b : fixedFieldE6 θ),
    CFSG.LeanEval.Ore.Chev.Coord Tag.E6 k (nd 3) (psiAd U) (b : k) →
      PhiB (xx hθ ⟨1, by decide⟩ a * U * xx hθ ⟨1, by decide⟩ (-s)) = PhiB U + a * N * (b : k) := by
  obtain ⟨N, hN, hF⟩ := CFSG.LeanEval.Ore.Chev.Fjk_xconj (hUE6 (k := k))
    (j := nd 2) (k := nd 3) (by decide) adjRoot_23
  refine ⟨N, hN, fun U a s b hb => ?_⟩
  unfold PhiB
  rw [map_mul, map_mul, psiAd_xx_1 hθ (h0 := by decide), psiAd_xx_1 hθ (h0 := by decide)]
  have hF' := hF (psiAd U) a s (b : k) hb
  have e : xUnit Tag.E6 k (nd 2) a * xUnit Tag.E6 k (nd 4) (θ a) * psiAd U *
      (xUnit Tag.E6 k (nd 2) (-s) * xUnit Tag.E6 k (nd 4) (θ (-s))) =
      xUnit Tag.E6 k (nd 4) (θ a) * ((xUnit Tag.E6 k (nd 2) a * psiAd U * xUnit Tag.E6 k (nd 2) (-s)) *
        xUnit Tag.E6 k (nd 4) (θ (-s))) := by
    rw [(xUnit_commute_24 a (θ a)).eq]; group
  rw [e, Fjk_B_xfix_left, Fjk_B_xfix_right]
  exact hF'

end CFSG.LeanEval.Ore.TwistedE6Core
