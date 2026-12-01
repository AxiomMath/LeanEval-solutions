module

public import LeanEval.Ore.Lie.POmegaPlus.Peel.LeviEven

/-!
# Levi lemma for odd `q` (spinor norm)
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin

variable {K : Type} [Field K] [Finite K] [Invertible (2 : K)]

theorem quadPlus_nondeg (n : ℕ) : (quadPlus n K).Nondegenerate :=
  QuadraticMap.nondegenerate_polar_iff.mp (nondegenerate_polarBilin_quadPlus n K)

/-- `Φ = (det, spinor norm)`. -/
noncomputable abbrev PhiP (n : ℕ) :
    OGP n K →* Kˣ × Multiplicative (TauCeti.SquareClassGroup K) :=
  CFSG.ClassicalInvolution.detSpinorNorm (quadPlus_nondeg (K := K) n)

theorem detSpinorNorm_psiP (n : ℕ) (o : OGP n K) : PhiP (n + 1) (psiP n o) = PhiP n o := by
  haveI : NeZero (2 : K) := ⟨Invertible.ne_zero (2 : K)⟩
  have key : (PhiP (K := K) (n + 1)).comp (psiP n) = PhiP n := by
    refine TauCeti.QuadraticMap.orthogonalGroup_hom_ext (quadPlus n K) (quadPlus_nondeg n)
      fun v _ => ?_
    haveI : Invertible (quadPlus (n + 1) K (extV n v)) := by
      rw [quadPlus_apply', Q_extV, ← quadPlus_apply']; infer_instance
    rw [MonoidHom.comp_apply, psiP_reflection, PhiP, PhiP,
      CFSG.ClassicalInvolution.detSpinorNorm_reflectionOrthogonal,
      CFSG.ClassicalInvolution.detSpinorNorm_reflectionOrthogonal]
    have hu : unitOfInvertible (quadPlus (n + 1) K (extV n v)) = unitOfInvertible (quadPlus n K v) :=
      Units.ext (by
        rw [val_unitOfInvertible, val_unitOfInvertible, quadPlus_apply', Q_extV,
          ← quadPlus_apply'])
    rw [hu]
  exact DFunLike.congr_fun key o

theorem comm_le_ker_PhiP (n : ℕ) {o : OGP n K} (ho : o ∈ commutator (OGP n K)) : PhiP n o = 1 := by
  have : commutator (OGP n K) ≤ (PhiP n).ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm (PhiP n g₁) (PhiP n g₂))
  exact this ho

theorem ker_PhiP_le_comm {n : ℕ} (hn : 3 ≤ n) {o : OGP n K} (ho : PhiP n o = 1) :
    o ∈ commutator (OGP n K) := by
  rw [comm_mem_iff (quadPlus n K) _ (commutator_orthogonalGroup_quadPlus hn)]
  exact ((CFSG.ClassicalInvolution.orthogonalGroup_index_four (nondegenerate_polarBilin_quadPlus n K)
    (plusPair_orth (K := K) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff]))
    (plusPair_orth (K := K) (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩) (by simp [Fin.ext_iff]))
    (plusPair_orth (K := K) (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩) (by simp [Fin.ext_iff]))).2 o).2 ho

theorem odd_key {n : ℕ} (hn : 3 ≤ n) (h : OGP n K) (hh : psiP n h ∈ commutator (OGP (n + 1) K)) :
    h ∈ commutator (OGP n K) := by
  have h1 := comm_le_ker_PhiP (n + 1) hh
  rw [detSpinorNorm_psiP] at h1
  exact ker_PhiP_le_comm hn h1

end CFSG.LeanEval.Ore
