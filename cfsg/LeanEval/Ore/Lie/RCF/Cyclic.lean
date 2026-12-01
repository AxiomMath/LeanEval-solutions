module

public import LeanEval.Ore.Lie.RCF.Good

/-!
# Rational canonical form: cyclic case

`good_of_basis`: an endomorphism with a cyclic vector is `Good`.
-/

public section

namespace CFSG.LeanEval.Ore.RCF

open Matrix Module

variable {K : Type*} [Field K]
variable {N : Type*} [AddCommGroup N] [Module K N]

theorem good_of_basis (g : N →ₗ[K] N) (v : N) (c : List K) (hc : c ≠ [])
    (b : Basis (Fin c.length) K N) (hb : ∀ j, b j = (g ^ (j : ℕ)) v)
    (hlast : (g ^ c.length) v = -∑ j : Fin c.length, c.get j • (g ^ (j : ℕ)) v) : Good g := by
  refine ⟨[c], c.length, by simpa using hc, by simp, b.equivFun, fun x => ?_⟩
  have key : (b.equivFun.toLinearMap ∘ₗ g) =
      (Matrix.toLin' (bdMat [c] c.length)) ∘ₗ b.equivFun.toLinearMap := by
    refine b.ext (fun j => ?_)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have e1 : b.equivFun (b j) = Pi.single j 1 := by
      ext i; rw [Basis.equivFun_self]; simp [Pi.single_apply, eq_comm]
    rw [e1, Matrix.toLin'_apply]
    ext a
    have hm : (bdMat [c] c.length *ᵥ Pi.single j (1:K)) a = bdMat [c] c.length a j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hm]
    have hgb : g (b j) = (g ^ ((j : ℕ) + 1)) v := by
      rw [hb, pow_succ' g, Module.End.mul_apply]
    by_cases hj : (j : ℕ) + 1 < c.length
    · have : g (b j) = b ⟨(j : ℕ) + 1, hj⟩ := by rw [hgb, hb]
      rw [this, Basis.equivFun_self]
      simp only [bdMat, bdEntry, Matrix.of_apply, compEntry]
      rw [if_pos (show (a : ℕ) < c.length ∧ (j : ℕ) < c.length from ⟨a.2, j.2⟩)]
      clear hb hlast hgb this e1 hm
      simp only [Fin.ext_iff]
      split_ifs <;> first | rfl | omega | (exfalso; omega) | (simp at *; omega)
    · have hj' : (j : ℕ) + 1 = c.length := by have := j.2; omega
      have : g (b j) = (g ^ c.length) v := by rw [hgb, hj']
      rw [this, hlast]
      simp only [← hb, map_neg, map_sum, map_smul, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, Basis.equivFun_self]
      simp only [bdMat, bdEntry, Matrix.of_apply, compEntry]
      rw [if_pos ⟨a.2, j.2⟩, if_neg (by have := a.2; omega), if_pos hj']
      simp [Pi.single_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a.2]
  have := LinearMap.congr_fun key x
  simpa using this

end CFSG.LeanEval.Ore.RCF
