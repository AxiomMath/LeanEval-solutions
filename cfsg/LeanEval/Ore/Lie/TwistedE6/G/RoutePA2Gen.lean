module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2
public import CFSG.LieType.Steinberg.Minuscule.RankOne
public import CFSG.LieType.Steinberg.Minuscule.ChevExtras

/-!
# Images of the elementary matrices under `φ₀` (route P, ²E₆ Levi)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley Matrix
open scoped MatrixGroups

variable {k : Type*} [Field k]

/-- the elementary matrix `1 + c E_{ij}` as an element of `SL₃` -/
@[expose] def tv (i j : Fin 3) (h : i ≠ j) (c : k) : SL(3, k) :=
  Matrix.SpecialLinearGroup.transvection h c

theorem coe_tv (i j : Fin 3) (h : i ≠ j) (c : k) :
    ((tv i j h c : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) = 1 + Matrix.single i j c := rfl

theorem tv_inv (i j : Fin 3) (h : i ≠ j) (c : k) : (tv i j h c)⁻¹ = tv i j h (-c) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_tv, Matrix.SpecialLinearGroup.coe_one]
  have h0 : Matrix.single i j c * Matrix.single i j (-c) = (0 : Matrix (Fin 3) (Fin 3) k) :=
    by classical exact Matrix.single_mul_single_of_ne c i j i h.symm (-c)
  have h1 : Matrix.single i j (-c) + Matrix.single i j c = (0 : Matrix (Fin 3) (Fin 3) k) := by
    rw [← Matrix.single_add]; simp
  calc (1 + Matrix.single i j c) * (1 + Matrix.single i j (-c))
      = 1 + (Matrix.single i j c + Matrix.single i j (-c)) + Matrix.single i j c *
          Matrix.single i j (-c) := by noncomm_ring
    _ = 1 := by rw [h0, add_comm (Matrix.single i j c), h1]; simp

local instance : NeZero e6Data.d := ⟨by decide +kernel⟩

theorem phi0Op_of_chain {g : SL(3, k)} {x : Fin e6Data.d} {t s : Fin 3} {c0 c1 c2 : Fin e6Data.d}
    (ht : t ≠ 2) (h : ChainP x t s c0 c1 c2) :
    phi0Op k g (Finsupp.single x 1) =
      repMat k t g 0 s • Finsupp.single c0 1 + repMat k t g 1 s • Finsupp.single c1 1 +
        repMat k t g 2 s • Finsupp.single c2 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have : ty x ≠ 2 := by rw [h1]; exact ht
  rw [phi0Op_chain this, Fin.sum_univ_three, h1, h2]
  rw [h1] at h3 h4 h5
  have e0 : chn (top x) t 0 = c0 := h3
  have e1 : chn (top x) t 1 = c1 := h4
  have e2 : chn (top x) t 2 = c2 := h5
  rw [e0, e1, e2]

theorem stdMat_apply (g : SL(3, k)) : stdMat k g = (g : Matrix (Fin 3) (Fin 3) k) := rfl

theorem repMat_zero (g : SL(3, k)) : repMat k 0 g = stdMat k g := by
  simp [repMat]

theorem repMat_one (g : SL(3, k)) : repMat k 1 g = dualMat k g := by
  simp [repMat]

theorem tv_inv_coe (i j : Fin 3) (h : i ≠ j) (c : k) :
    (((tv i j h c)⁻¹ : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) = 1 + Matrix.single i j (-c) := by
  rw [tv_inv]; rfl

theorem std_t01 (c : k) : stdMat k (tv 0 1 (by decide) c) = !![1, c, 0; 0, 1, 0; 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [stdMat_apply, coe_tv, Matrix.single_apply]

theorem dual_t01 (c : k) : dualMat k (tv 0 1 (by decide) c) = !![1, 0, 0; 0, 1, c; 0, 0, 1] := by
  show Smat k * (((tv 0 1 (by decide) c)⁻¹ : SL(3, k)) : Matrix (Fin 3) (Fin 3) k)ᵀ * Smat k = _
  have e : (1 + Matrix.single (0 : Fin 3) 1 (-c) : Matrix (Fin 3) (Fin 3) k) =
      !![1, -c, 0; 0, 1, 0; 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]
  rw [tv_inv_coe, e]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Smat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

/-- expand `φ₀ g` on a basis vector whose weight pattern is `h` -/
theorem phi0Op_pat (g : SL(3, k)) (x : Fin e6Data.d) :
    (pat x = (1, 0) → phi0Op k g (Finsupp.single x 1) =
      g 0 0 • Finsupp.single x 1 + g 1 0 • Finsupp.single (sR nA x) 1 +
        g 2 0 • Finsupp.single (sR nC (sR nA x)) 1) ∧
    (pat x = (-1, 1) → phi0Op k g (Finsupp.single x 1) =
      g 0 1 • Finsupp.single (sR nA x) 1 + g 1 1 • Finsupp.single x 1 +
        g 2 1 • Finsupp.single (sR nC x) 1) ∧
    (pat x = (0, -1) → phi0Op k g (Finsupp.single x 1) =
      g 0 2 • Finsupp.single (sR nA (sR nC x)) 1 + g 1 2 • Finsupp.single (sR nC x) 1 +
        g 2 2 • Finsupp.single x 1) ∧
    (pat x = (0, 1) → phi0Op k g (Finsupp.single x 1) =
      dualMat k g 0 0 • Finsupp.single x 1 + dualMat k g 1 0 • Finsupp.single (sR nC x) 1 +
        dualMat k g 2 0 • Finsupp.single (sR nA (sR nC x)) 1) ∧
    (pat x = (1, -1) → phi0Op k g (Finsupp.single x 1) =
      dualMat k g 0 1 • Finsupp.single (sR nC x) 1 + dualMat k g 1 1 • Finsupp.single x 1 +
        dualMat k g 2 1 • Finsupp.single (sR nA x) 1) ∧
    (pat x = (-1, 0) → phi0Op k g (Finsupp.single x 1) =
      dualMat k g 0 2 • Finsupp.single (sR nC (sR nA x)) 1 + dualMat k g 1 2 • Finsupp.single (sR nA x) 1 +
        dualMat k g 2 2 • Finsupp.single x 1) ∧
    (pat x = (0, 0) → phi0Op k g (Finsupp.single x 1) = Finsupp.single x 1) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [phi0Op_of_chain (by decide) (chain_10 x h), repMat_zero]; rfl
  · rw [phi0Op_of_chain (by decide) (chain_m11 x h), repMat_zero]; rfl
  · rw [phi0Op_of_chain (by decide) (chain_0m1 x h), repMat_zero]; rfl
  · rw [phi0Op_of_chain (by decide) (chain_01 x h), repMat_one]
  · rw [phi0Op_of_chain (by decide) (chain_1m1 x h), repMat_one]
  · rw [phi0Op_of_chain (by decide) (chain_m10 x h), repMat_one]
  · exact phi0Op_triv (chain_00 x h)

theorem wtA_of_pat {x : Fin e6Data.d} {a b : ℤ} (h : pat x = (a, b)) : e6Data.wt x nA = a :=
  congrArg Prod.fst h
theorem wtC_of_pat {x : Fin e6Data.d} {a b : ℤ} (h : pat x = (a, b)) : e6Data.wt x nC = b :=
  congrArg Prod.snd h

theorem phi0_t01 (c : k) :
    phi0Op k (tv 0 1 (by decide) c) = e6Data_valid.blockOp k nA !![1, c; 0, 1] := by
  refine ext_single fun x => ?_
  have P := phi0Op_pat (tv 0 1 (by decide) c) x
  rcases pat_cases x with h | h | h | h | h | h | h
  · rw [P.1 h, e6Data_valid.blockOp_single_of_eq_one k (wtA_of_pat h)]
    simp [coe_tv, Matrix.single_apply]
  · rw [P.2.1 h, e6Data_valid.blockOp_single_of_eq_neg_one k (wtA_of_pat h)]
    simp [coe_tv, Matrix.single_apply, sR_eq]
  · rw [P.2.2.1 h, e6Data_valid.blockOp_single_of_eq_zero k (wtA_of_pat h)]
    simp [coe_tv, Matrix.single_apply]
  · rw [P.2.2.2.1 h, e6Data_valid.blockOp_single_of_eq_zero k (wtA_of_pat h), dual_t01]
    simp
  · rw [P.2.2.2.2.1 h, e6Data_valid.blockOp_single_of_eq_one k (wtA_of_pat h), dual_t01]
    simp [sR_eq]
  · rw [P.2.2.2.2.2.1 h, e6Data_valid.blockOp_single_of_eq_neg_one k (wtA_of_pat h), dual_t01]
    simp [sR_eq]
  · rw [P.2.2.2.2.2.2 h, e6Data_valid.blockOp_single_of_eq_zero k (wtA_of_pat h)]


theorem dual_t10 (c : k) : dualMat k (tv 1 0 (by decide) c) = !![1, 0, 0; 0, 1, 0; 0, c, 1] := by
  show Smat k * (((tv 1 0 (by decide) c)⁻¹ : SL(3, k)) : Matrix (Fin 3) (Fin 3) k)ᵀ * Smat k = _
  have e : (1 + Matrix.single (1 : Fin 3) 0 (-c) : Matrix (Fin 3) (Fin 3) k) =
      !![1, 0, 0; -c, 1, 0; 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]
  rw [tv_inv_coe, e]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Smat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

theorem phi0_t10 (c : k) :
    phi0Op k (tv 1 0 (by decide) c) = e6Data_valid.blockOp k nA !![1, 0; c, 1] := by
  refine ext_single fun x => ?_
  have P := phi0Op_pat (tv 1 0 (by decide) c) x
  rcases pat_cases x with h | h | h | h | h | h | h
  · rw [P.1 h, e6Data_valid.blockOp_single_of_eq_one k (wtA_of_pat h)]
    simp [coe_tv, Matrix.single_apply, sR_eq]
  · rw [P.2.1 h, e6Data_valid.blockOp_single_of_eq_neg_one k (wtA_of_pat h)]
    simp [coe_tv, Matrix.single_apply, sR_eq]
  · rw [P.2.2.1 h, e6Data_valid.blockOp_single_of_eq_zero k (wtA_of_pat h)]
    simp [coe_tv, Matrix.single_apply, sR_eq]
  · rw [P.2.2.2.1 h, e6Data_valid.blockOp_single_of_eq_zero k (wtA_of_pat h), dual_t10]
    simp [sR_eq]
  · rw [P.2.2.2.2.1 h, e6Data_valid.blockOp_single_of_eq_one k (wtA_of_pat h), dual_t10]
    simp [sR_eq]
  · rw [P.2.2.2.2.2.1 h, e6Data_valid.blockOp_single_of_eq_neg_one k (wtA_of_pat h), dual_t10]
    simp [sR_eq]
  · rw [P.2.2.2.2.2.2 h, e6Data_valid.blockOp_single_of_eq_zero k (wtA_of_pat h)]

theorem dual_t12 (c : k) : dualMat k (tv 1 2 (by decide) c) = !![1, c, 0; 0, 1, 0; 0, 0, 1] := by
  show Smat k * (((tv 1 2 (by decide) c)⁻¹ : SL(3, k)) : Matrix (Fin 3) (Fin 3) k)ᵀ * Smat k = _
  have e : (1 + Matrix.single (1 : Fin 3) 2 (-c) : Matrix (Fin 3) (Fin 3) k) =
      !![1, 0, 0; 0, 1, -c; 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]
  rw [tv_inv_coe, e]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Smat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

theorem phi0_t12 (c : k) :
    phi0Op k (tv 1 2 (by decide) c) = e6Data_valid.blockOp k nC !![1, c; 0, 1] := by
  refine ext_single fun x => ?_
  have P := phi0Op_pat (tv 1 2 (by decide) c) x
  rcases pat_cases x with h | h | h | h | h | h | h
  · rw [P.1 h, e6Data_valid.blockOp_single_of_eq_zero k (wtC_of_pat h)]
    simp [coe_tv, Matrix.single_apply, sR_eq]
  · rw [P.2.1 h, e6Data_valid.blockOp_single_of_eq_one k (wtC_of_pat h)]
    simp [coe_tv, Matrix.single_apply, sR_eq]
  · rw [P.2.2.1 h, e6Data_valid.blockOp_single_of_eq_neg_one k (wtC_of_pat h)]
    simp [coe_tv, Matrix.single_apply, sR_eq]
  · rw [P.2.2.2.1 h, e6Data_valid.blockOp_single_of_eq_one k (wtC_of_pat h), dual_t12]
    simp [sR_eq]
  · rw [P.2.2.2.2.1 h, e6Data_valid.blockOp_single_of_eq_neg_one k (wtC_of_pat h), dual_t12]
    simp [sR_eq]
  · rw [P.2.2.2.2.2.1 h, e6Data_valid.blockOp_single_of_eq_zero k (wtC_of_pat h), dual_t12]
    simp [sR_eq]
  · rw [P.2.2.2.2.2.2 h, e6Data_valid.blockOp_single_of_eq_zero k (wtC_of_pat h)]

theorem dual_t21 (c : k) : dualMat k (tv 2 1 (by decide) c) = !![1, 0, 0; c, 1, 0; 0, 0, 1] := by
  show Smat k * (((tv 2 1 (by decide) c)⁻¹ : SL(3, k)) : Matrix (Fin 3) (Fin 3) k)ᵀ * Smat k = _
  have e : (1 + Matrix.single (2 : Fin 3) 1 (-c) : Matrix (Fin 3) (Fin 3) k) =
      !![1, 0, 0; 0, 1, 0; 0, -c, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]
  rw [tv_inv_coe, e]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Smat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

theorem phi0_t21 (c : k) :
    phi0Op k (tv 2 1 (by decide) c) = e6Data_valid.blockOp k nC !![1, 0; c, 1] := by
  refine ext_single fun x => ?_
  have P := phi0Op_pat (tv 2 1 (by decide) c) x
  rcases pat_cases x with h | h | h | h | h | h | h
  · rw [P.1 h, e6Data_valid.blockOp_single_of_eq_zero k (wtC_of_pat h)]
    simp [coe_tv, Matrix.single_apply, sR_eq]
  · rw [P.2.1 h, e6Data_valid.blockOp_single_of_eq_one k (wtC_of_pat h)]
    simp [coe_tv, Matrix.single_apply, sR_eq]
  · rw [P.2.2.1 h, e6Data_valid.blockOp_single_of_eq_neg_one k (wtC_of_pat h)]
    simp [coe_tv, Matrix.single_apply, sR_eq]
  · rw [P.2.2.2.1 h, e6Data_valid.blockOp_single_of_eq_one k (wtC_of_pat h), dual_t21]
    simp [sR_eq]
  · rw [P.2.2.2.2.1 h, e6Data_valid.blockOp_single_of_eq_neg_one k (wtC_of_pat h), dual_t21]
    simp [sR_eq]
  · rw [P.2.2.2.2.2.1 h, e6Data_valid.blockOp_single_of_eq_zero k (wtC_of_pat h), dual_t21]
    simp [sR_eq]
  · rw [P.2.2.2.2.2.2 h, e6Data_valid.blockOp_single_of_eq_zero k (wtC_of_pat h)]

end CFSG.LeanEval.Ore.TwistedE6Core
