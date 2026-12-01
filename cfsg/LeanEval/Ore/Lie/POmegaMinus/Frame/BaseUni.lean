module

public import LeanEval.Ore.Lie.POmegaMinus.Base.Main
public import LeanEval.Ore.Lie.POmegaMinus.Levi

/-!
# The unipotents `[[1,0],[s,1]]`, `[[1,t],[0,1]]` of `SL₂(F)` act on `Ω⁻₄` as Eichler transformations
`E(f₀,w)` resp. `E(e₀,w)`.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus.Base

open Matrix CFSG.LeanEval.Ore.OmegaMinus

variable {K : Type} [Field K] [Finite K] (b c : K) [Fact (Irreducible (fp b c))]

/-- vector supported on the anisotropic plane. -/
@[expose] def wvec (z0 z1 : K) : Idx 1 → K := fun i => match i with
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr 0) => z0
  | .inr (.inr 1) => z1

theorem wvec_supp (z0 z1 : K) : wvec z0 z1 (.inl 0) = 0 ∧ wvec z0 z1 (.inr (.inl 0)) = 0 := ⟨rfl, rfl⟩

/-- `[[1,0],[s,1]]` -/
@[expose] noncomputable def Nlow (s : F b c) : Matrix.SpecialLinearGroup (Fin 2) (F b c) :=
  ⟨!![1, 0; s, 1], by simp [Matrix.det_fin_two_of]⟩

/-- `[[1,t],[0,1]]` -/
@[expose] noncomputable def Nup (t : F b c) : Matrix.SpecialLinearGroup (Fin 2) (F b c) :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two_of]⟩

theorem eichF0_e (z0 z1 : K) (v : Idx 1 → K) :
    eichFun b c (F0 0) (wvec z0 z1) v (.inl 0) = v (.inl 0) := by
  simp only [eichFun, Bf_F0_right]
  simp [F0, wvec, Pi.single_apply]

theorem eichF0_f (z0 z1 : K) (v : Idx 1 → K) :
    eichFun b c (F0 0) (wvec z0 z1) v (.inr (.inl 0)) =
      v (.inr (.inl 0)) - Bf b c v (wvec z0 z1) - Q 1 K b c (wvec z0 z1) * v (.inl 0) := by
  simp only [eichFun, Bf_F0_right]
  simp [F0, wvec, Pi.single_apply]

theorem eichF0_a0 (z0 z1 : K) (v : Idx 1 → K) :
    eichFun b c (F0 0) (wvec z0 z1) v (.inr (.inr 0)) = v (.inr (.inr 0)) + v (.inl 0) * z0 := by
  simp only [eichFun, Bf_F0_right]
  simp [F0, wvec, Pi.single_apply]

theorem eichF0_a1 (z0 z1 : K) (v : Idx 1 → K) :
    eichFun b c (F0 0) (wvec z0 z1) v (.inr (.inr 1)) = v (.inr (.inr 1)) + v (.inl 0) * z1 := by
  simp only [eichFun, Bf_F0_right]
  simp [F0, wvec, Pi.single_apply]

theorem alg_Q_wvec (z0 z1 : K) :
    algebraMap K (F b c) (Q 1 K b c (wvec z0 z1)) = wv b c z0 z1 * sg b c (wv b c z0 z1) := by
  have h := rt_aeval b c
  simp only [AdjoinRoot.algebraMap_eq] at h ⊢
  simp only [Q, CFSG.MatrixModel.minusQuadCore, wvec, wv, sg_rt, map_sub, map_mul, map_add, map_pow,
    sg_of, AdjoinRoot.algebraMap_eq, map_neg, Finset.univ_unique, Finset.sum_singleton,
    Fin.default_eq_zero, map_zero, zero_mul, add_zero, map_ofNat]
  linear_combination (AdjoinRoot.of (fp b c) z1 ^ 2) * h

theorem alg_B_wvec (v : Idx 1 → K) (z0 z1 : K) :
    algebraMap K (F b c) (Bf b c v (wvec z0 z1)) =
      sg b c (wv b c (v (.inr (.inr 0))) (v (.inr (.inr 1)))) * wv b c z0 z1 +
        wv b c (v (.inr (.inr 0))) (v (.inr (.inr 1))) * sg b c (wv b c z0 z1) := by
  have h := rt_aeval b c
  simp only [AdjoinRoot.algebraMap_eq] at h ⊢
  simp only [Bf, wvec, wv, sg_rt, map_sub, map_mul, map_add, sg_of, AdjoinRoot.algebraMap_eq, map_neg,
    Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, map_zero, zero_mul, add_zero,
    mul_zero, map_ofNat]
  linear_combination (2 * AdjoinRoot.of (fp b c) (v (.inr (.inr 1))) * AdjoinRoot.of (fp b c) z1) * h

theorem wv_add_smul (a0 a1 x z0 z1 : K) :
    wv b c (a0 + x * z0) (a1 + x * z1) = wv b c a0 a1 + algebraMap K (F b c) x * wv b c z0 z1 := by
  simp only [wv, map_add, map_mul]; ring

theorem act_Nlow (s : F b c) (z0 z1 : K) (hz : wv b c z0 z1 = sg b c s) (v : Idx 1 → K) :
    act b c (Nlow b c s) v = eichFun b c (F0 0) (wvec z0 z1) v := by
  apply Phi_inj b c
  rw [act_spec]
  have hs : s = sg b c (wv b c z0 z1) := by rw [hz, sg_sg]
  have e1 := wv_add_smul b c (v (.inr (.inr 0))) (v (.inr (.inr 1))) (v (.inl 0)) z0 z1
  have hQ := alg_Q_wvec b c z0 z1
  have hB := alg_B_wvec b c v z0 z1
  simp only [AdjoinRoot.algebraMap_eq] at e1 hQ hB
  subst hs
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Phi, Nlow, ct, Matrix.mul_apply, Fin.sum_univ_two, eichF0_e, eichF0_f, eichF0_a0, eichF0_a1,
      e1, hQ, hB, sg_sg] <;> ring

theorem eichE0_e (z0 z1 : K) (v : Idx 1 → K) :
    eichFun b c (E0 0) (wvec z0 z1) v (.inl 0) =
      v (.inl 0) - Bf b c v (wvec z0 z1) - Q 1 K b c (wvec z0 z1) * v (.inr (.inl 0)) := by
  simp only [eichFun, Bf_E0_right]
  simp [E0, wvec, Pi.single_apply]

theorem eichE0_f (z0 z1 : K) (v : Idx 1 → K) :
    eichFun b c (E0 0) (wvec z0 z1) v (.inr (.inl 0)) = v (.inr (.inl 0)) := by
  simp only [eichFun, Bf_E0_right]
  simp [E0, wvec, Pi.single_apply]

theorem eichE0_a0 (z0 z1 : K) (v : Idx 1 → K) :
    eichFun b c (E0 0) (wvec z0 z1) v (.inr (.inr 0)) = v (.inr (.inr 0)) + v (.inr (.inl 0)) * z0 := by
  simp only [eichFun, Bf_E0_right]
  simp [E0, wvec, Pi.single_apply]

theorem eichE0_a1 (z0 z1 : K) (v : Idx 1 → K) :
    eichFun b c (E0 0) (wvec z0 z1) v (.inr (.inr 1)) = v (.inr (.inr 1)) + v (.inr (.inl 0)) * z1 := by
  simp only [eichFun, Bf_E0_right]
  simp [E0, wvec, Pi.single_apply]

theorem act_Nup (t : F b c) (z0 z1 : K) (hz : wv b c z0 z1 = -t) (v : Idx 1 → K) :
    act b c (Nup b c t) v = eichFun b c (E0 0) (wvec z0 z1) v := by
  apply Phi_inj b c
  rw [act_spec]
  have ht : t = -wv b c z0 z1 := by rw [hz, neg_neg]
  have e1 := wv_add_smul b c (v (.inr (.inr 0))) (v (.inr (.inr 1))) (v (.inr (.inl 0))) z0 z1
  have hQ := alg_Q_wvec b c z0 z1
  have hB := alg_B_wvec b c v z0 z1
  simp only [AdjoinRoot.algebraMap_eq] at e1 hQ hB
  subst ht
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Phi, Nup, ct, Matrix.mul_apply, Fin.sum_univ_two, eichE0_e, eichE0_f, eichE0_a0, eichE0_a1,
      e1, hQ, hB, sg_sg] <;> ring

theorem rho_Nlow (s : F b c) (z0 z1 : K) (hz : wv b c z0 z1 = sg b c s) :
    rho b c (Nlow b c s) = zlow b c (wvec z0 z1) (wvec_supp z0 z1) := by
  apply Units.ext
  have key : ∀ v, ((rho b c (Nlow b c s) : GL (Idx 1) K) : Matrix (Idx 1) (Idx 1) K) *ᵥ v =
      ((zlow b c (wvec z0 z1) (wvec_supp z0 z1) : GL (Idx 1) K) : Matrix (Idx 1) (Idx 1) K) *ᵥ v := by
    intro v
    rw [rho_mulVec, act_Nlow b c s z0 z1 hz]
    exact (CFSG.LeanEval.Ore.OmegaMinus.act_eichGL b c (F0 0) (wvec z0 z1) _ _ v).symm
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem rho_Nup (t : F b c) (z0 z1 : K) (hz : wv b c z0 z1 = -t) :
    rho b c (Nup b c t) = zup b c (wvec z0 z1) (wvec_supp z0 z1) := by
  apply Units.ext
  have key : ∀ v, ((rho b c (Nup b c t) : GL (Idx 1) K) : Matrix (Idx 1) (Idx 1) K) *ᵥ v =
      ((zup b c (wvec z0 z1) (wvec_supp z0 z1) : GL (Idx 1) K) : Matrix (Idx 1) (Idx 1) K) *ᵥ v := by
    intro v
    rw [rho_mulVec, act_Nup b c t z0 z1 hz]
    exact (CFSG.LeanEval.Ore.OmegaMinus.act_eichGL b c (E0 0) (wvec z0 z1) _ _ v).symm
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

end CFSG.LeanEval.Ore.OmegaMinus.Base
