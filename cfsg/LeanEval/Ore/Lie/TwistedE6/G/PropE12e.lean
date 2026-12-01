module

public import LeanEval.Ore.Lie.TwistedE6.G.PropE12d

/-!
# ²E₆ I3(C), double edge `1 – 2`, layer (c3): H2 for direction A (existing `j=1`, new `j=2`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.TauCetiBridge.BigCell CFSG.ClassicalInvolution.ModelFacts
  CFSG.LieType.Steinberg.Adjoint CFSG.LeanEval.Ore.GaussAbstract Polynomial

open CFSG.LeanEval.Ore.Chev (Fjk AdjRoot idxH idxNeg idxNegPair eRow eCol rootVec_inl_apply Ay Fmat Emat Ymat
  Xmat Ecoord ddeg)

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem ddeg_E6_23_le_one : ddeg Tag.E6 (nd 2) (nd 3) ≤ 1 := by
  have hne : (nd 3 : Fin Tag.E6.rank) ≠ nd 2 := by decide
  have h1 : (-(Pi.single (nd 3) 1 : Fin Tag.E6.rank → ℤ)) ≠ Pi.single (nd 2) 1 := fun h => by
    have := congrFun h (nd 3)
    simp [Pi.single_apply, hne] at this
  have h2 : (-(Pi.single (nd 3) 1 : Fin Tag.E6.rank → ℤ)) ≠ -Pi.single (nd 2) 1 := fun h => by
    have := congrFun (neg_injective h) (nd 3)
    simp [Pi.single_apply, hne] at this
  have := CFSG.LieType.Chevalley.EvenOddRadical.string_le_one (τ := Tag.E6) (Or.inr (Or.inl rfl))
    (isRoot_neg_single Tag.E6 (nd 3)) h1 h2
  unfold ddeg
  omega

theorem Ymat_zero6 (j : Fin Tag.E6.rank) : Ymat (K := k) j 0 = 1 := by
  have : (yUnit Tag.E6 k j 0 : Module.End k (RootModule Tag.E6 k)) = 1 := yOp_zero j
  unfold Ymat
  rw [this, map_one]

theorem Ymat_row_h6 {i j : Fin Tag.E6.rank} (hij : i ≠ j) (w : k) (a : Fin (nLab Tag.E6)) :
    Ymat (K := k) j w (idxH i) a = if a = idxH i then 1 else 0 := by
  rw [← eval_PAm6]
  have := CFSG.LeanEval.Ore.Chev.Ay_row_h hij a
  simp only [PAm6, Matrix.map_apply, this]
  split_ifs <;> simp

theorem row_mul_unit6 {M N : Matrix (Fin (nLab Tag.E6)) (Fin (nLab Tag.E6)) k} {r : Fin (nLab Tag.E6)}
    (hM : ∀ a, M r a = if a = r then 1 else 0) (a : Fin (nLab Tag.E6)) : (M * N) r a = N r a := by
  simp [Matrix.mul_apply, hM]

theorem pair_row (x y : k) (a : Fin (nLab Tag.E6)) :
    (Ymat (nd 2) x * Ymat (nd 4) y) (idxH (nd 3)) a = if a = idxH (nd 3) then 1 else 0 := by
  have h0 : ∀ a, Ymat (K := k) (nd 2) x (idxH (nd 3)) a = if a = idxH (nd 3) then 1 else 0 :=
    fun a => Ymat_row_h6 (by decide) x a
  have h1 : ∀ a, Ymat (K := k) (nd 4) y (idxH (nd 3)) a = if a = idxH (nd 3) then 1 else 0 :=
    fun a => Ymat_row_h6 (by decide) y a
  rw [row_mul_unit6 h0, h1]

theorem natMat_conj_yy1 (U : fixedGroup k θ) (w : k) :
    natMat Tag.E6 k ((psiAd (yy hθ ⟨1, by decide⟩ (-w) * U * yy hθ ⟨1, by decide⟩ w) : ModGL Tag.E6 k) :
      Module.End k (RootModule Tag.E6 k)) =
      (Ymat (nd 2) (-w) * Ymat (nd 4) (-θ w)) * natMat Tag.E6 k ((psiAd U : ModGL Tag.E6 k) :
        Module.End k (RootModule Tag.E6 k)) * (Ymat (nd 2) w * Ymat (nd 4) (θ w)) := by
  rw [map_mul, map_mul, psiAd_yy_1 hθ (h0 := by decide), psiAd_yy_1 hθ (h0 := by decide)]
  simp only [Units.val_mul, map_mul, Ymat, map_neg]

end CFSG.LeanEval.Ore.TwistedE6Core
