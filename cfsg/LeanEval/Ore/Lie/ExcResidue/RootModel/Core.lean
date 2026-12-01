module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.Entry
public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfGen

/-!
# Fixed-point-freeness of `c` on a graded layer from a probe certificate
(certified executable model, WP3)
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable {τ : Tag} {p : ℕ}

theorem commute_zero {n : ℕ} (c : Module.End (ZMod p) (RootModule τ (ZMod p)))
    (E : Fin n → Module.End (ZMod p) (RootModule τ (ZMod p))) (u v : Fin n → Label τ)
    (P Linv : Matrix (Fin n) (Fin n) (ZMod p))
    (hP : ∀ j i, (c * E i - E i * c) (Finsupp.single (u j) 1) (v j) = P j i)
    (hI : Linv * P = 1) (s : Fin n → ZMod p)
    (hs : c * (∑ i, s i • E i) = (∑ i, s i • E i) * c) : s = 0 := by
  have h0 : ∑ i, s i • (c * E i - E i * c) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul] at hs ⊢
    exact sub_eq_zero.2 hs
  have h1 : P.mulVec s = 0 := by
    funext j
    have := congrArg (fun F : Module.End (ZMod p) (RootModule τ (ZMod p)) =>
      F (Finsupp.single (u j) 1) (v j)) h0
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.coe_finset_sum,
      Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      Finsupp.coe_zero, Pi.zero_apply, hP] at this
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  have := congrArg Linv.mulVec h1
  rw [Matrix.mulVec_mulVec, hI, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  exact this

end CFSG.LeanEval.Ore.ExcResidue.RM
