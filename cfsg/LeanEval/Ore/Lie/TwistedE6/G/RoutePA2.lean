module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2Data
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The A₂ on E₆ nodes `0, 2` as a representation `SL₃(k) → End(V₂₇)` (route P, ²E₆ Levi)

`φ₀ g` acts on each 3-chain of weights by `g` (standard chains) or `S g⁻ᵀ S` (dual chains) and
trivially on the 9 trivial weights.  The hom property is formal from the chain facts.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley Matrix
open scoped MatrixGroups

variable (k : Type*) [Field k]

local instance : NeZero e6Data.d := ⟨by decide +kernel⟩

/-- the antidiagonal sign matrix with `S² = 1` -/
@[expose] def Smat : Matrix (Fin 3) (Fin 3) k := !![0, 0, 1; 0, -1, 0; 1, 0, 0]

theorem Smat_mul_self : Smat k * Smat k = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Smat, Matrix.mul_apply, Fin.sum_univ_three]

/-- the matrix of `g` in the standard chain coordinates -/
@[expose] def stdMat : SL(3, k) →* Matrix (Fin 3) (Fin 3) k where
  toFun g := (g : Matrix (Fin 3) (Fin 3) k)
  map_one' := rfl
  map_mul' g h := Matrix.SpecialLinearGroup.coe_mul g h

/-- the matrix of `g` in the dual chain coordinates: `S (g⁻¹)ᵀ S` -/
@[expose] def dualMat : SL(3, k) →* Matrix (Fin 3) (Fin 3) k where
  toFun g := Smat k * ((g⁻¹ : SL(3, k)) : Matrix (Fin 3) (Fin 3) k)ᵀ * Smat k
  map_one' := by
    simp only [inv_one, Matrix.SpecialLinearGroup.coe_one, Matrix.transpose_one, mul_one]
    exact Smat_mul_self k
  map_mul' g h := by
    have hS := Smat_mul_self k
    simp only [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
    generalize ((g⁻¹ : SL(3, k)) : Matrix (Fin 3) (Fin 3) k)ᵀ = G
    generalize ((h⁻¹ : SL(3, k)) : Matrix (Fin 3) (Fin 3) k)ᵀ = H
    generalize Smat k = S at hS ⊢
    calc S * (G * H) * S = S * G * (S * S) * H * S := by rw [hS]; simp only [mul_assoc, mul_one]
      _ = _ := by simp only [mul_assoc]

/-- coordinates matrix by chain type: standard (0) or dual (1) -/
@[expose] def repMat (t : Fin 3) : SL(3, k) →* Matrix (Fin 3) (Fin 3) k :=
  if t = 1 then dualMat k else stdMat k

/-- the representation on `V₂₇ = Fin 27 →₀ k` -/
@[expose] def phi0Op (g : SL(3, k)) : Module.End k (Fin e6Data.d →₀ k) :=
  Finsupp.linearCombination k fun x =>
    if ty x = 2 then Finsupp.single x 1
    else ∑ i : Fin 3, (repMat k (ty x) g i (slot x)) • Finsupp.single (chn (top x) (ty x) i) 1

variable {k}

theorem phi0Op_triv {g : SL(3, k)} {x : Fin e6Data.d} (h : ty x = 2) :
    phi0Op k g (Finsupp.single x 1) = Finsupp.single x 1 := by
  simp [phi0Op, h]

theorem phi0Op_chain {g : SL(3, k)} {x : Fin e6Data.d} (h : ty x ≠ 2) :
    phi0Op k g (Finsupp.single x 1) =
      ∑ i : Fin 3, (repMat k (ty x) g i (slot x)) • Finsupp.single (chn (top x) (ty x) i) 1 := by
  simp [phi0Op, h]

theorem phi0Op_one : phi0Op k 1 = 1 := by
  refine ext_single fun x => ?_
  by_cases h : ty x = 2
  · rw [phi0Op_triv h]; rfl
  · rw [phi0Op_chain h, Module.End.one_apply]
    have : ∀ t : Fin 3, repMat k t 1 = 1 := fun t => by
      unfold repMat; split_ifs <;> exact map_one _
    simp only [this, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [chn_slot x h]

theorem phi0Op_mul (g h : SL(3, k)) : phi0Op k (g * h) = phi0Op k g * phi0Op k h := by
  refine ext_single fun x => ?_
  by_cases hx : ty x = 2
  · simp only [Module.End.mul_apply, phi0Op_triv hx]
  · simp only [Module.End.mul_apply, phi0Op_chain hx, map_sum, map_smul]
    have hc : ∀ i : Fin 3, phi0Op k g (Finsupp.single (chn (top x) (ty x) i) 1) =
        ∑ l : Fin 3, (repMat k (ty x) g l i) • Finsupp.single (chn (top x) (ty x) l) 1 := by
      intro i
      have h1 : ty (chn (top x) (ty x) i) ≠ 2 := by rw [chn_ty x hx i]; exact hx
      rw [phi0Op_chain h1, chn_ty x hx i, chn_slot' x hx i, chn_top x hx i]
    simp only [hc, Finset.smul_sum, smul_smul, map_mul, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- `φ₀ : SL₃(k) →* End V₂₇` -/
@[expose] def phi0 : SL(3, k) →* Module.End k (Fin e6Data.d →₀ k) where
  toFun := phi0Op k
  map_one' := phi0Op_one
  map_mul' := phi0Op_mul

end CFSG.LeanEval.Ore.TwistedE6Core
