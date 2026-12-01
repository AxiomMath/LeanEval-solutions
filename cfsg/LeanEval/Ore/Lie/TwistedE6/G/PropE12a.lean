module

public import LeanEval.Ore.Lie.TwistedE6.G.PropEnd2
public import LeanEval.Ore.Lie.F4.GaussH2Entry
public import LeanEval.Ore.Lie.F4.GaussH2Str
public import LeanEval.Ore.Lie.F4.GaussH2Deg

/-!
# ²E₆ I3(C), double edge `1 – 2`, layer (a): `Φ` functionals and the H1 statements

`j = 1`: `E₆` pair `{α₃, α₅}` (`nd 2, nd 4`), parameters in `k`.  `j = 2`: `α₄` (`nd 3`), parameters in `F_q`.
Direction A (existing coordinate at `j=1`, new at `j=2`): `Φ_A = F_{α₄, α₃} ∘ ψ`.
Direction B (existing coordinate at `j=2`, new at `j=1`): `Φ_B = F_{α₃, α₄} ∘ ψ`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.TauCetiBridge.BigCell CFSG.ClassicalInvolution.ModelFacts
  CFSG.LieType.Steinberg.Adjoint

open CFSG.LeanEval.Ore.Chev (Fjk AdjRoot idxH idxNeg idxNegPair eRow rootVec_inl_apply Ay Fmat Emat Ymat
  Xmat Ecoord)

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem hUE6 : CFSG.LeanEval.Ore.Chev.UnitStr Tag.E6 k :=
  CFSG.LeanEval.Ore.Chev.unitStr_simplyLaced (τ := Tag.E6) (Or.inr (Or.inl rfl)) k

theorem adjRoot_32 : AdjRoot Tag.E6 (nd 3) (nd 2) := by
  have : (Pi.single (nd 3) 1 + Pi.single (nd 2) 1 : Fin Tag.E6.rank → ℤ) ∈ rootFinset Tag.E6 := by
    decide +kernel
  exact mem_rootFinset.1 this

theorem adjRoot_23 : AdjRoot Tag.E6 (nd 2) (nd 3) := CFSG.LeanEval.Ore.Chev.adjRoot_comm adjRoot_32

theorem xOp_apply_inl_ne' {τ : Tag} {K : Type} [Field K] {i j : Fin τ.rank} (hji : j ≠ i) (c : K)
    (v : RootModule τ K) : xOp τ K i c v (Sum.inl j) = v (Sum.inl j) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]
  | single l r =>
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]
    congr 1
    rcases l with m | α
    · rw [xOp, Finsupp.linearCombination_single, one_smul]
      simp [hVec, rootVec_inl_apply]
    · rw [xOp, Finsupp.linearCombination_single, one_smul]
      dsimp only
      split_ifs with h1 h2
      · simp [Finsupp.single_apply]
      · simp [Finsupp.add_apply, hVec, rootVec_inl_apply, Finsupp.single_apply, hji]
      · simp [Finsupp.finset_sum_apply, rootVec_inl_apply, Finsupp.single_apply]

theorem xOp_fix_root' {τ : Tag} {K : Type} [Field K] {i : Fin τ.rank} (c : K) {γ : Fin τ.rank → ℤ}
    (hγ : IsRoot τ γ) (h1 : γ ≠ Pi.single i 1) (h2 : γ ≠ -Pi.single i 1)
    (h3 : ¬ IsRoot τ (γ + Pi.single i 1)) :
    xOp τ K i c (Finsupp.single (Sum.inr ⟨γ, hγ⟩) 1) = Finsupp.single (Sum.inr ⟨γ, hγ⟩) 1 := by
  classical
  have hs : stringUp τ i γ = 0 := by
    obtain ⟨-, hs⟩ := isRoot_add_smul_single_iff hγ i h1 h2
    by_contra hp
    have := (hs 1).2 ⟨by omega, by omega⟩
    exact h3 (by simpa using this)
  rw [xOp, Finsupp.linearCombination_single, one_smul]
  simp only [if_neg h1, if_neg h2, hs]
  simp [CFSG.TauCetiBridge.BigCell.rootVec_eq_single hγ]

/-- `x_{α₅}` fixes the column `e_{-(α₄+α₃)}` (direction A: right multiplication). -/
theorem natMat_xfix_right_A (c : k) (W : ModGL Tag.E6 k) :
    natMat Tag.E6 k
        ((W * xUnit Tag.E6 k (nd 4) c : ModGL Tag.E6 k) :
          Module.End k (RootModule Tag.E6 k))
        (idxH (nd 3)) (idxNegPair (nd 3) (nd 2) adjRoot_32) =
      natMat Tag.E6 k (W : Module.End k (RootModule Tag.E6 k))
        (idxH (nd 3)) (idxNegPair (nd 3) (nd 2) adjRoot_32) := by
  unfold idxH idxNegPair
  rw [eRow, natMat_apply_posEquiv, natMat_apply_posEquiv,
    Units.val_mul, Module.End.mul_apply, coe_xUnit]
  have hγ := IsRoot.neg adjRoot_32
  have h34 : (nd 3 : Fin Tag.E6.rank) ≠ nd 4 := by decide
  have h24 : (nd 2 : Fin Tag.E6.rank) ≠ nd 4 := by decide
  have h32 : (nd 3 : Fin Tag.E6.rank) ≠ nd 2 := by decide
  have key : xOp Tag.E6 k (nd 4) c (Finsupp.single (Sum.inr ⟨-(Pi.single (nd 3) 1 + Pi.single (nd 2) 1), hγ⟩) 1) =
      Finsupp.single (Sum.inr ⟨-(Pi.single (nd 3) 1 + Pi.single (nd 2) 1), hγ⟩) 1 := by
    refine xOp_fix_root' c hγ ?_ ?_ ?_
    · intro h
      have := congrFun h (nd 3)
      simp [Pi.single_apply, h34, h24, h34.symm, h24.symm, h32, h32.symm] at this
    · intro h
      have := congrFun h (nd 3)
      simp [Pi.single_apply, h34, h24, h34.symm, h24.symm, h32, h32.symm] at this
    · intro h
      have : (-(Pi.single (nd 3) 1 + Pi.single (nd 2) 1) + Pi.single (nd 4) 1 : Fin Tag.E6.rank → ℤ) ∈
          rootFinset Tag.E6 := mem_rootFinset.2 h
      revert this
      decide +kernel
  rw [key]

end CFSG.LeanEval.Ore.TwistedE6Core
