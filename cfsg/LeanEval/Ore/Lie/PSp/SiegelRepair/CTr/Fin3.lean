module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTr.Dec3
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTr.Calc3
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Calc
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# `CTrans` at `n = 3`: transfer of the finite table to an arbitrary field `K` with `|K| ∈ {2,3}`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

lemma idm_eq {R : Type} [Ring R] : (Matrix.of (idm : M3 R)) = (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [idm, Matrix.one_apply]

lemma Pm_eq {R : Type} [Field R] (c : Matrix (Fin 3) (Fin 3) R) (hc : cᵀ = c)
    (y z : Fin 3 → R) (κ κ' ε : R) :
    Matrix.of (smulm ε (mul3 (addm idm (mul3 (addm (smulm κ (outm y)) (smulm κ' (outm z))) c))
      (A0m : M3 R))) =
    ε • ((1 + (κ • vecMulVec y y + κ' • vecMulVec z z) * c) * (1 + Eu 0 1)) := by
  have h01 : c 1 0 = c 0 1 := by simpa using congrFun₂ hc 0 1
  have h02 : c 2 0 = c 0 2 := by simpa using congrFun₂ hc 0 2
  have h12 : c 2 1 = c 1 2 := by simpa using congrFun₂ hc 1 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [smulm, mul3, addm, idm, outm, A0m, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_three, vecMulVec_apply, Eu_apply, h01, h02, h12] <;> ring

lemma det3_eq {R : Type} [CommRing R] (a : M3 R) : (Matrix.of a).det = det3 a := by
  rw [Matrix.det_fin_three]; simp [det3]; ring

lemma mw_iff {R : Type} [CommRing R] [DecidableEq R] (a : M3 R) :
    mw a = true ↔ ∃ i j k l : Fin 3, a i j * a k l - a i l * a k j ≠ 0 := by
  simp [mw]

lemma goodP_spec (p : ℕ) (c0 c1 c2 c3 c4 c5 y0 y1 y2 z0 z1 z2 κ κ' ε : ZMod p)
    (h : goodP p c0 c1 c2 c3 c4 c5 y0 y1 y2 z0 z1 z2 κ κ' ε = true) :
    (Matrix.of (Pm p c0 c1 c2 c3 c4 c5 y0 y1 y2 z0 z1 z2 κ κ' ε)).det = 1 ∧
    ((∃ i j, i ≠ j ∧ Matrix.of (Pm p c0 c1 c2 c3 c4 c5 y0 y1 y2 z0 z1 z2 κ κ' ε) i j ≠ 0) ∨
      ∃ i j, Matrix.of (Pm p c0 c1 c2 c3 c4 c5 y0 y1 y2 z0 z1 z2 κ κ' ε) i i ≠
        Matrix.of (Pm p c0 c1 c2 c3 c4 c5 y0 y1 y2 z0 z1 z2 κ κ' ε) j j) ∧
    (∃ i j k l : Fin 3, (Matrix.of (Pm p c0 c1 c2 c3 c4 c5 y0 y1 y2 z0 z1 z2 κ κ' ε) - 1) i j *
        (Matrix.of (Pm p c0 c1 c2 c3 c4 c5 y0 y1 y2 z0 z1 z2 κ κ' ε) - 1) k l -
        (Matrix.of (Pm p c0 c1 c2 c3 c4 c5 y0 y1 y2 z0 z1 z2 κ κ' ε) - 1) i l *
        (Matrix.of (Pm p c0 c1 c2 c3 c4 c5 y0 y1 y2 z0 z1 z2 κ κ' ε) - 1) k j ≠ 0) ∧
    (p = 3 → ∃ i j k l : Fin 3, (Matrix.of (Pm p c0 c1 c2 c3 c4 c5 y0 y1 y2 z0 z1 z2 κ κ' ε) + 1) i j *
        (Matrix.of (Pm p c0 c1 c2 c3 c4 c5 y0 y1 y2 z0 z1 z2 κ κ' ε) + 1) k l -
        (Matrix.of (Pm p c0 c1 c2 c3 c4 c5 y0 y1 y2 z0 z1 z2 κ κ' ε) + 1) i l *
        (Matrix.of (Pm p c0 c1 c2 c3 c4 c5 y0 y1 y2 z0 z1 z2 κ κ' ε) + 1) k j ≠ 0) := by
  set P := Pm p c0 c1 c2 c3 c4 c5 y0 y1 y2 z0 z1 z2 κ κ' ε with hP
  unfold goodP at h
  simp only [← hP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd, hm1⟩, hm3⟩, hns⟩ := h
  have e1 : Matrix.of (addm P (smulm (-1) idm)) = Matrix.of P - 1 := by
    rw [← idm_eq]; ext i j; simp [addm, smulm, sub_eq_add_neg]
  have e2 : Matrix.of (addm P idm) = Matrix.of P + 1 := by
    rw [← idm_eq]; ext i j; simp [addm]
  refine ⟨by rw [det3_eq]; exact hd, ?_, ?_, ?_⟩
  · rcases hns with h | h
    · exact Or.inl h
    · exact Or.inr ⟨0, 1, h⟩
  · obtain ⟨i, j, k, l, hne⟩ := (mw_iff _).1 hm1
    have q : ∀ a b, addm P (smulm (-1) idm) a b = (Matrix.of P - 1) a b := fun a b => by
      have := congrFun₂ e1 a b; simpa using this
    refine ⟨i, j, k, l, ?_⟩
    rwa [q, q, q, q] at hne
  · intro hp
    rcases hm3 with h | h
    · exact absurd hp (by simpa using h)
    · obtain ⟨i, j, k, l, hne⟩ := (mw_iff _).1 h
      have q : ∀ a b, addm P idm a b = (Matrix.of P + 1) a b := fun a b => by
        have := congrFun₂ e2 a b; simpa using this
      refine ⟨i, j, k, l, ?_⟩
      rwa [q, q, q, q] at hne

end CFSG.LeanEval.Ore
