module

public import LeanEval.Ore.Lie.TrialityD4.GaussTwY1Poly

/-!
# ³D₄: `core10`, the dirt polynomial of the short-orbit step on the long coordinate.

`Ecoordt 0 (y₁(-w) q₀ y₁(w)) = P(w, σw, σ²w)` for the polynomial `Rpoly` of `GaussTwY1Poly`
(row `h_{α₂}` of `Y(-w)` is a unit row), of degree `≤ 2` in each variable, nonzero as soon as
`Ecoordt 0 q₀ ≠ 0`; `bad_set_Ppoly_d` gives at most `2(1+q+q²)` bad `w`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg.TwistedD4
  CFSG.LeanEval.Ore.GaussAbstract CFSG.TauCetiBridge.BigCell

open CFSG.LeanEval.Ore.Chev (idxH idxNeg)

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

theorem core10 (hfrob : ∀ c : K, σ c = c ^ Nat.card (fixedField σ))
    (hq : 4 ≤ Nat.card (fixedField σ)) (hcard : Nat.card K = Nat.card (fixedField σ) ^ 3)
    {q0 : twistedGroup σ} (hne : Ecoordt ⟨0, by decide⟩ q0 ≠ 0) :
    ∃ B : Finset K, B.card ≤ 2 * (1 + Nat.card (fixedField σ) + Nat.card (fixedField σ) ^ 2) ∧
      ∀ w ∉ B, Ecoordt ⟨0, by decide⟩
        (yy hσ ⟨1, by decide⟩ (-w) * q0 * yy hσ ⟨1, by decide⟩ w) ≠ 0 := by
  classical
  set q := Nat.card (fixedField σ) with hqdef
  set Q := natMat d4 K (((q0 : adjointGroup d4 K) : ModGL d4 K) : Module.End K (RootModule d4 K))
    with hQdef
  have hK5 : 5 ≤ Nat.card K := by
    rw [hcard]
    have := Nat.pow_le_pow_left hq 3
    norm_num at this
    omega
  have hP : Rpoly Q (idxH (nd 2)) (idxNeg (nd 2)) ≠ 0 := by
    refine Rpoly_ne_zero_gen hK5 0 Q _ (Or.inl ?_)
    exact hne
  obtain ⟨B, hBc, hB⟩ := bad_set_Ppoly_d (σ := σ) q 2 (by omega) (by omega) hfrob _ hP
    (degreeOf_Rpoly Q _ _)
  refine ⟨B, hBc, fun w hw => ?_⟩
  have h2 := natMat_conj_y1 hσ q0 w
  have h3 := eval_Ppoly Q (idxH (nd 2)) (idxNeg (nd 2)) ![w, σ w, σ (σ w)]
  have : Ecoordt ⟨0, by decide⟩ (yy hσ ⟨1, by decide⟩ (-w) * q0 * yy hσ ⟨1, by decide⟩ w) =
      MvPolynomial.eval ![w, σ w, σ (σ w)] (Rpoly Q (idxH (nd 2)) (idxNeg (nd 2))) := by
    rw [eval_Rpoly_eq, h3]
    unfold Ecoordt
    rw [h2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rfl
  rw [this]
  exact hB w hw

end CFSG.LeanEval.Ore.TrialityD4Core
