module

public import LeanEval.Ore.Lie.TwistedE6.G.FourFpf2c
public import LeanEval.Ore.Lie.ExcResidue.MatCover.GF16
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# ²E₆(4), node 0: the root operators of `V₂₇` as `0/1` matrices (characteristic 2)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley

local instance : NeZero e6Data.d := ⟨by decide +kernel⟩

/-- the `0/1` matrix of the root operator `E_{k0}` (signs vanish in characteristic 2) -/
@[expose] def Rm (K : Type*) [Field K] (k0 : ℕ) : Matrix (Fin e6Data.d) (Fin e6Data.d) K :=
  Matrix.of fun b a => if 2 ≤ dig (e6Data.op k0) a ∧ dig (e6Data.op k0) a / 2 - 1 = (b : ℕ) then 1 else 0

variable {K : Type*} [Field K]

/-- the matrix `M` as an endomorphism of `V₂₇` -/
@[expose] def toEndM (M : Matrix (Fin e6Data.d) (Fin e6Data.d) K) : Module.End K (Fin e6Data.d →₀ K) :=
  Matrix.toLinAlgEquiv (Finsupp.basisSingleOne : Module.Basis (Fin e6Data.d) K _) M

theorem toEndM_single (M : Matrix (Fin e6Data.d) (Fin e6Data.d) K) (a : Fin e6Data.d) :
    toEndM M (Finsupp.single a 1) = ∑ b, M b a • Finsupp.single b (1 : K) := by
  have h := Matrix.toLin_self (Finsupp.basisSingleOne : Module.Basis (Fin e6Data.d) K _)
    (Finsupp.basisSingleOne : Module.Basis (Fin e6Data.d) K _) M a
  have hb : ∀ i, (Finsupp.basisSingleOne : Module.Basis (Fin e6Data.d) K _) i =
      Finsupp.single i 1 := fun i => by simp
  have e : toEndM M = Matrix.toLin (Finsupp.basisSingleOne : Module.Basis (Fin e6Data.d) K _)
    (Finsupp.basisSingleOne : Module.Basis (Fin e6Data.d) K _) M := rfl
  rw [e, ← hb a, h]
  simp [hb]

theorem toEndM_mul (M N : Matrix (Fin e6Data.d) (Fin e6Data.d) K) :
    toEndM (M * N) = toEndM M * toEndM N := map_mul _ _ _

theorem toEndM_add (M N : Matrix (Fin e6Data.d) (Fin e6Data.d) K) :
    toEndM (M + N) = toEndM M + toEndM N := map_add _ _ _

theorem toEndM_smul (c : K) (M : Matrix (Fin e6Data.d) (Fin e6Data.d) K) :
    toEndM (c • M) = c • toEndM M := map_smul _ _ _

theorem toEndM_injective : Function.Injective (toEndM (K := K)) :=
  (Matrix.toLinAlgEquiv _).injective

/-- `E_{k0} = toEndM (Rm k0)` in characteristic 2 -/
theorem E_eq_Rm (h2 : (2 : K) = 0) (k0 : ℕ) : e6Data.E K k0 = toEndM (Rm K k0) := by
  refine ext_single fun a => ?_
  rw [MinData.E, toEnd_single, toEndM_single]
  unfold digVec
  have hneg : (-1 : K) = 1 := by linear_combination -h2
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨_, h.2⟩ : Fin e6Data.d)]
    · simp [Rm, h.1, hneg]
    · intro b _ hb
      have : ¬ (2 ≤ dig (e6Data.op k0) a ∧ dig (e6Data.op k0) a / 2 - 1 = (b : ℕ)) := fun hh =>
        hb (Fin.ext hh.2.symm)
      simp [Rm, this]
    · simp
  · refine (Finset.sum_eq_zero fun b _ => ?_).symm
    have : ¬ (2 ≤ dig (e6Data.op k0) a ∧ dig (e6Data.op k0) a / 2 - 1 = (b : ℕ)) := fun hh =>
      h ⟨hh.1, hh.2 ▸ b.2⟩
    simp [Rm, this]

end CFSG.LeanEval.Ore.TwistedE6Core
