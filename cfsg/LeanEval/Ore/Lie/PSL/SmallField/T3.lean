module

public import LeanEval.Ore.Lie.PSL.SmallField.T3Data
public import LeanEval.Ore.Lie.PSL.SmallField.RegMap

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix

theorem tab1_idx : ∀ e ∈ tab1, e.2.2.2 < 5 := by decide +kernel

theorem T3Z (A : M3) (hdet : A.det ≠ 0) (hr : ¬ RankOne A) (c0 r0 : Fin 3 → ZMod 2)
    (hc : c0 ≠ 0) (hr0 : r0 ≠ 0) : RFact A c0 r0 := by
  obtain ⟨e, he, hA⟩ := cover1 A hdet hr
  obtain ⟨h1, h2, h3⟩ := tab1_ok e he
  have hidx := tab1_idx e he
  set T := dm e.2.1 with hT
  set Ti := dm e.2.2.1 with hTi
  have hc' : T *ᵥ c0 ≠ 0 := fun h => hc (mulVec_eq_zero_of_inv T Ti h2 c0 h)
  have hr' : r0 ᵥ* Ti ≠ 0 := fun h => hr0 (vecMul_eq_zero_of_inv T Ti h2 r0 h)
  obtain ⟨e2, he2, hi2, hc2, hr2⟩ := cover2 ⟨e.2.2.2, hidx⟩ (T *ᵥ c0) (r0 ᵥ* Ti) hc' hr'
  obtain ⟨b1, b2, b3, b4, b5⟩ := tab2_ok e2 he2
  have hrep : dm (repCodes.getD e.2.2.2 0) = T * A * Ti := by rw [← h3, hA]
  have hF : RFact (T * A * Ti) (T *ᵥ c0) (r0 ᵥ* Ti) := by
    refine ⟨dm e2.2.2.2.1, dm e2.2.2.2.2, b1, b2, ?_, ?_, ?_⟩
    · have hi2' : e2.1 = e.2.2.2 := hi2
      rw [← hrep, ← hi2']; exact b3
    · rw [← hc2]; exact b4
    · rw [← hr2]; exact b5
  have h4 := rfact_conj Ti T h2 h1 hF
  have eA : Ti * (T * A * Ti) * T = A := by
    calc Ti * (T * A * Ti) * T = (Ti * T) * A * (Ti * T) := by simp only [mul_assoc]
      _ = A := by rw [h2]; simp
  have ec : Ti *ᵥ (T *ᵥ c0) = c0 := by simp [mulVec_mulVec, h2]
  have er : (r0 ᵥ* Ti) ᵥ* T = r0 := by simp [vecMul_vecMul, h2]
  rwa [eA, ec, er] at h4

/-- Base case (dimension 3) over any field with two elements. -/
theorem T3 {K : Type*} [Field K] [Fintype K] (hK : Fintype.card K = 2)
    (A : Matrix (Fin 3) (Fin 3) K) (hA : Good A) (c0 r0 : Fin 3 → K) (hc : c0 ≠ 0)
    (hr : r0 ≠ 0) : RFact A c0 r0 := by
  obtain ⟨hdet, hnr, -⟩ := hA
  let e : ZMod 2 ≃+* K := ZMod.ringEquivOfPrime K Nat.prime_two hK
  have hdet' : (A.map e.symm).det ≠ 0 := by
    have : (A.map e.symm).det = e.symm A.det := by
      exact (RingHom.map_det e.symm.toRingHom A).symm
    rw [this]
    exact fun h => hdet.ne_zero (e.symm.injective (by rw [h, map_zero]))
  have hnr' : ¬ RankOne (A.map e.symm) := by
    rintro ⟨a, b, ha, hb, hab⟩
    apply hnr
    refine ⟨e ∘ a, e ∘ b, ?_, ?_, ?_⟩
    · intro h; apply ha; funext i; exact e.injective (by simpa using congrFun h i)
    · intro h; apply hb; funext i; exact e.injective (by simpa using congrFun h i)
    · ext i j
      have := congrFun (congrFun hab i) j
      have h2 : (A.map e.symm - 1) i j = e.symm ((A - 1) i j) := by
        by_cases hij : i = j <;> simp [Matrix.sub_apply, Matrix.one_apply, hij]
      rw [h2, vecMulVec_apply] at this
      have := congrArg e this
      simpa [vecMulVec_apply] using this
  have hc' : e.symm ∘ c0 ≠ 0 := by
    intro h; apply hc; funext i; exact e.symm.injective (by simpa using congrFun h i)
  have hr' : e.symm ∘ r0 ≠ 0 := by
    intro h; apply hr; funext i; exact e.symm.injective (by simpa using congrFun h i)
  have h := rfact_map e (T3Z _ hdet' hnr' _ _ hc' hr')
  have e1 : (A.map e.symm).map e = A := by ext i j; simp
  have e2 : e ∘ (e.symm ∘ c0) = c0 := by funext i; simp
  have e3 : e ∘ (e.symm ∘ r0) = r0 := by funext i; simp
  rwa [e1, e2, e3] at h

end CFSG.LeanEval.Ore.F2
