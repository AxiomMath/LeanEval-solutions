module

public import LeanEval.Ore.Lie.PSL.SmallField.SplitSmallData4
public import LeanEval.Ore.Lie.PSL.SmallField.SplitSmallData5
public import LeanEval.Ore.Lie.PSL.SmallField.SplitClassify
public import LeanEval.Ore.Lie.PSL.SmallField.RegGood

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix

theorem model_all (k : ℕ) (hk : k = 2 ∨ k = 3) (d : ℕ) (hd : d < 3)
    (c0 r0 : Fin (k + 2) → ZMod 2) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    SpecP (modK (ZMod 2) (k + 2) d + 1) c0 r0 := by
  rcases hk with rfl | rfl <;> interval_cases d
  · exact model4_0 c0 r0 hc hr
  · exact model4_1 c0 r0 hc hr
  · exact model4_2 c0 r0 hc hr
  · exact model5_0 c0 r0 hc hr
  · exact model5_1 c0 r0 hc hr
  · exact model5_2 c0 r0 hc hr

/-- **Rank 2, dimensions 4 and 5.** -/
theorem split_vec_small_proof {K : Type*} [Field K] [Fintype K] (hK : Fintype.card K = 2)
    (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 3)
    (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (hA : Good A) (hrk : Matrix.rank (A - 1) = 2)
    (c0 r0 : Fin (k + 2) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) : SpecP A c0 r0 := by
  have hm : k = 2 ∨ k = 3 := by omega
  obtain ⟨d, hd, T, Ti, h1, h2, h3⟩ := classify hK hm A hA.1 hrk
  let e : ZMod 2 ≃+* K := ZMod.ringEquivOfPrime K Nat.prime_two hK
  have hc1 : T *ᵥ c0 ≠ 0 := fun h => hc (by
    have := congrArg (fun z => Ti *ᵥ z) h
    simpa [Matrix.mulVec_mulVec, h2] using this)
  have hr1 : r0 ᵥ* Ti ≠ 0 := fun h => hr (by
    have := congrArg (fun z => z ᵥ* T) h
    simpa [Matrix.vecMul_vecMul, h2] using this)
  have hc' : e.symm ∘ (T *ᵥ c0) ≠ 0 := by
    intro h; apply hc1; funext i; exact e.symm.injective (by simpa using congrFun h i)
  have hr' : e.symm ∘ (r0 ᵥ* Ti) ≠ 0 := by
    intro h; apply hr1; funext i; exact e.symm.injective (by simpa using congrFun h i)
  have hmod := SpecP_map e (model_all k hm d hd _ _ hc' hr')
  have e1 : (modK (ZMod 2) (k + 2) d + 1).map e = modK K (k + 2) d + 1 := by
    have hm' := modK_map e (k + 2) d
    ext i j
    have := congrFun (congrFun hm' i) j
    simp only [Matrix.map_apply] at this
    by_cases hij : i = j
    · subst hij; simpa [Matrix.add_apply, Matrix.one_apply, map_add] using this
    · simpa [Matrix.add_apply, Matrix.one_apply, hij, map_add] using this
  have e2 : e ∘ (e.symm ∘ (T *ᵥ c0)) = T *ᵥ c0 := by funext i; simp
  have e3 : e ∘ (e.symm ∘ (r0 ᵥ* Ti)) = r0 ᵥ* Ti := by funext i; simp
  rw [e1, e2, e3, ← h3] at hmod
  exact SpecP_conj T Ti h1 h2 hmod

end CFSG.LeanEval.Ore.F2
