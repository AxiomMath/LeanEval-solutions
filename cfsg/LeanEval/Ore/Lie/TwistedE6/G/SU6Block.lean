module

public import LeanEval.Ore.Lie.TwistedE6.G.SU6Tab
public import CFSG.LieType.Steinberg.Minuscule.RankOne

/-!
# `φ₆` of the simple elementary matrices is the library `blockOp` (the `SU₆` embedding)

`φ₆ (1 + c E_{i,i+1}) = blockOp (node i) [[1, c], [0, 1]]` and the lower analogue.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley Matrix
open scoped MatrixGroups

local instance : NeZero e6Data.d := ⟨by decide +kernel⟩

variable {k : Type*} [Field k]

theorem phi6_single (g : SL(6, k)) (y : Fin e6Data.d) :
    phi6 k g (Finsupp.single y 1) = ∑ x, N6 k g x y • Finsupp.single x (1 : k) := by
  have h := Matrix.toLin_self (Finsupp.basisSingleOne : Module.Basis (Fin e6Data.d) k _)
    (Finsupp.basisSingleOne : Module.Basis (Fin e6Data.d) k _) (N6 k g) y
  have hb : ∀ i, (Finsupp.basisSingleOne : Module.Basis (Fin e6Data.d) k _) i =
      Finsupp.single i 1 := fun i => by simp
  have e : phi6 k g = Matrix.toLin (Finsupp.basisSingleOne : Module.Basis (Fin e6Data.d) k _)
    (Finsupp.basisSingleOne : Module.Basis (Fin e6Data.d) k _) (N6 k g) := rfl
  rw [e, ← hb y, h]
  simp [hb]

theorem phi6_tv6_single (i j : Fin 6) (h : i ≠ j) (c : k) (y : Fin e6Data.d) :
    phi6 k (tv6 i j h c) (Finsupp.single y 1) = Finsupp.single y 1 +
      c • ∑ x, ((Bint (Eint i j) x y : ℤ) : k) • Finsupp.single x (1 : k) := by
  rw [phi6_single, N6_tv6]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, add_smul,
    Finset.sum_add_distrib, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  congr 1
  simp [Finsupp.single_apply]

theorem sum_pat {E : Matrix (Fin 6) (Fin 6) ℤ} {n : Fin (Tag.rank .E6)} {w : ℤ}
    (h : patChk E n w = true) (y : Fin e6Data.d) :
    ∑ x, ((Bint E x y : ℤ) : k) • Finsupp.single x (1 : k) =
      if e6Data.wt y n = w then Finsupp.single (sR n y) (1 : k) else 0 := by
  by_cases hw : e6Data.wt y n = w
  · simp [patChk_spec h _ y, hw]
  · simp [patChk_spec h _ y, hw]

theorem phi6_upper (i : Fin 5) (c : k) :
    phi6 k (tv6 i.castSucc i.succ (Fin.castSucc_lt_succ.ne) c) =
      e6Data_valid.blockOp k (su6Node i) !![1, c; 0, 1] := by
  refine ext_single fun y => ?_
  rw [phi6_tv6_single, sum_pat (upChk i) y]
  rcases e6Data_valid.wt_mem y (su6Node i) with hw | hw | hw
  · rw [e6Data_valid.blockOp_single_of_eq_neg_one k hw, if_pos hw, ← sR_eq]
    simp [add_comm]
  · rw [e6Data_valid.blockOp_single_of_eq_zero k hw, if_neg (by rw [hw]; decide)]
    simp
  · rw [e6Data_valid.blockOp_single_of_eq_one k hw, if_neg (by rw [hw]; decide)]
    simp

theorem phi6_lower (i : Fin 5) (c : k) :
    phi6 k (tv6 i.succ i.castSucc (Fin.castSucc_lt_succ.ne') c) =
      e6Data_valid.blockOp k (su6Node i) !![1, 0; c, 1] := by
  refine ext_single fun y => ?_
  rw [phi6_tv6_single, sum_pat (lowChk i) y]
  rcases e6Data_valid.wt_mem y (su6Node i) with hw | hw | hw
  · rw [e6Data_valid.blockOp_single_of_eq_neg_one k hw, if_neg (by rw [hw]; decide)]
    simp
  · rw [e6Data_valid.blockOp_single_of_eq_zero k hw, if_neg (by rw [hw]; decide)]
    simp
  · rw [e6Data_valid.blockOp_single_of_eq_one k hw, if_pos hw, ← sR_eq]
    simp

end CFSG.LeanEval.Ore.TwistedE6Core
