module

public import LeanEval.Ore.Lie.POmegaMinus.Embed

/-!
# Embedding Ω⁻_{2m+2} → Ω⁻_{2m+4} with the new hyperbolic pair at the extreme positions `e₀, f₀`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open CFSG.Open Matrix

/-- Splitting `Idx (m+1) ≃ Idx m ⊕ Fin 2` off a new hyperbolic plane. -/
@[expose] def splitFun0 (m : ℕ) : Idx m ⊕ Fin 2 → Idx (m + 1)
  | .inl (.inl i) => .inl i.succ
  | .inl (.inr (.inl i)) => .inr (.inl i.succ)
  | .inl (.inr (.inr j)) => .inr (.inr j)
  | .inr 0 => .inl 0
  | .inr 1 => .inr (.inl 0)

theorem splitFun0_bijective (m : ℕ) : Function.Bijective (splitFun0 m) := by
  constructor
  · intro x y h
    rcases x with ((i | i | j) | a) <;> rcases y with ((i' | i' | j') | a') <;>
      (try fin_cases a) <;> (try fin_cases a') <;>
      simp [splitFun0, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm] at h ⊢ <;>
      first | exact h | skip
  · rintro (i | i | j)
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inl (.inl i), rfl⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact ⟨.inr 1, rfl⟩
      · exact ⟨.inl (.inr (.inl i)), rfl⟩
    · exact ⟨.inl (.inr (.inr j)), rfl⟩

/-- The splitting as an equivalence. -/
@[expose] noncomputable def splitEquiv0 (m : ℕ) : Idx m ⊕ Fin 2 ≃ Idx (m + 1) :=
  Equiv.ofBijective _ (splitFun0_bijective m)

theorem Q_split0 (m : ℕ) {K : Type} [Field K] (b c : K) (w : Idx (m + 1) → K) :
    Q (m + 1) K b c w = Q m K b c (fun x => w (splitFun0 m (.inl x))) +
      w (splitFun0 m (.inr 0)) * w (splitFun0 m (.inr 1)) := by
  simp only [Q, CFSG.MatrixModel.minusQuadCore, Fin.sum_univ_succ, splitFun0]
  ring

/-- Block matrix `diag(M, 1)` reindexed to `Idx (m+1)`. -/
@[expose] noncomputable def blk0 (m : ℕ) (K : Type) [Field K] :
    Matrix (Idx m) (Idx m) K →* Matrix (Idx (m + 1)) (Idx (m + 1)) K where
  toFun M := (fromBlocks M 0 0 (1 : Matrix (Fin 2) (Fin 2) K)).submatrix (splitEquiv0 m).symm
    (splitEquiv0 m).symm
  map_one' := by simp [fromBlocks_one]
  map_mul' M N := by
    simp [fromBlocks_multiply, Matrix.submatrix_mul_equiv]

theorem blk0_mulVec_split (m : ℕ) {K : Type} [Field K] (M : Matrix (Idx m) (Idx m) K)
    (v : Idx (m + 1) → K) :
    (fun z => (blk0 m K M *ᵥ v) (splitEquiv0 m z)) =
      (fromBlocks M 0 0 (1 : Matrix (Fin 2) (Fin 2) K)) *ᵥ (fun z => v (splitEquiv0 m z)) := by
  funext z
  simp only [blk0, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mulVec, dotProduct]
  rw [← (splitEquiv0 m).sum_comp]
  simp [Matrix.submatrix_apply]

theorem blk0_isometry (m : ℕ) {K : Type} [Field K] (b c : K) (A : Matrix (Idx m) (Idx m) K)
    (hA : ∀ v, Q m K b c (A *ᵥ v) = Q m K b c v) (v : Idx (m + 1) → K) :
    Q (m + 1) K b c (blk0 m K A *ᵥ v) = Q (m + 1) K b c v := by
  have key := blk0_mulVec_split m A v
  have hs : ∀ z, (blk0 m K A *ᵥ v) (splitFun0 m z) =
      ((fromBlocks A 0 0 (1 : Matrix (Fin 2) (Fin 2) K)) *ᵥ (fun z => v (splitEquiv0 m z))) z := by
    intro z; exact congrFun key z
  have hv : (fun z => v (splitEquiv0 m z)) =
      Sum.elim (fun x => v (splitFun0 m (.inl x))) (fun j => v (splitFun0 m (.inr j))) := by
    funext z; rcases z with z | z <;> rfl
  rw [Q_split0, Q_split0 m b c v]
  simp only [hs, hv, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr, mulVec_zero, add_zero,
    zero_add, one_mulVec, hA, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, Pi.add_apply, Pi.zero_apply, mulVec_zero]

/-- Extension by the identity on a new hyperbolic plane, on the isometry group. -/
@[expose] noncomputable def embedGL0 (m : ℕ) (K : Type) [Field K] :
    Matrix.GeneralLinearGroup (Idx m) K →* Matrix.GeneralLinearGroup (Idx (m + 1)) K :=
  Units.map (blk0 m K)

end CFSG.LeanEval.Ore.OmegaMinus
