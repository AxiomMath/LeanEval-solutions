module

public import LeanEval.Ore.Lie.POmegaMinus.Defs

/-!
# Embedding Ω⁻_{2m+2} ↪ Ω⁻_{2m+4} (sub-lemma 1)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open CFSG.Open Matrix

/-- Splitting `Idx (m+1) ≃ Idx m ⊕ Fin 2` off a new hyperbolic plane. -/
def splitFun (m : ℕ) : Idx m ⊕ Fin 2 → Idx (m + 1)
  | .inl (.inl i) => .inl i.castSucc
  | .inl (.inr (.inl i)) => .inr (.inl i.castSucc)
  | .inl (.inr (.inr j)) => .inr (.inr j)
  | .inr 0 => .inl (Fin.last m)
  | .inr 1 => .inr (.inl (Fin.last m))

theorem splitFun_bijective (m : ℕ) : Function.Bijective (splitFun m) := by
  constructor
  · intro x y h
    rcases x with ((i | i | j) | a) <;> rcases y with ((i' | i' | j') | a') <;>
      (try fin_cases a) <;> (try fin_cases a') <;>
      simp [splitFun, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm] at h ⊢ <;>
      first | exact h | skip
  · rintro (i | i | j)
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inl (.inl i), rfl⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · exact ⟨.inr 1, rfl⟩
      · exact ⟨.inl (.inr (.inl i)), rfl⟩
    · exact ⟨.inl (.inr (.inr j)), rfl⟩

/-- The splitting as an equivalence. -/
@[expose] noncomputable def splitEquiv (m : ℕ) : Idx m ⊕ Fin 2 ≃ Idx (m + 1) :=
  Equiv.ofBijective _ (splitFun_bijective m)

theorem Q_split (m : ℕ) {K : Type} [Field K] (b c : K) (w : Idx (m + 1) → K) :
    Q (m + 1) K b c w = Q m K b c (fun x => w (splitFun m (.inl x))) +
      w (splitFun m (.inr 0)) * w (splitFun m (.inr 1)) := by
  simp only [Q, CFSG.MatrixModel.minusQuadCore, Fin.sum_univ_castSucc, splitFun]
  ring

/-- Block matrix `diag(M, 1)` reindexed to `Idx (m+1)`. -/
@[expose] noncomputable def blk (m : ℕ) (K : Type) [Field K] :
    Matrix (Idx m) (Idx m) K →* Matrix (Idx (m + 1)) (Idx (m + 1)) K where
  toFun M := (fromBlocks M 0 0 (1 : Matrix (Fin 2) (Fin 2) K)).submatrix (splitEquiv m).symm
    (splitEquiv m).symm
  map_one' := by simp [fromBlocks_one]
  map_mul' M N := by
    simp [fromBlocks_multiply, Matrix.submatrix_mul_equiv]

theorem blk_mulVec_split (m : ℕ) {K : Type} [Field K] (M : Matrix (Idx m) (Idx m) K)
    (v : Idx (m + 1) → K) :
    (fun z => (blk m K M *ᵥ v) (splitEquiv m z)) =
      (fromBlocks M 0 0 (1 : Matrix (Fin 2) (Fin 2) K)) *ᵥ (fun z => v (splitEquiv m z)) := by
  funext z
  simp only [blk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mulVec, dotProduct]
  rw [← (splitEquiv m).sum_comp]
  simp [Matrix.submatrix_apply]

theorem blk_isometry (m : ℕ) {K : Type} [Field K] (b c : K) (A : Matrix (Idx m) (Idx m) K)
    (hA : ∀ v, Q m K b c (A *ᵥ v) = Q m K b c v) (v : Idx (m + 1) → K) :
    Q (m + 1) K b c (blk m K A *ᵥ v) = Q (m + 1) K b c v := by
  have key := blk_mulVec_split m A v
  have hs : ∀ z, (blk m K A *ᵥ v) (splitFun m z) =
      ((fromBlocks A 0 0 (1 : Matrix (Fin 2) (Fin 2) K)) *ᵥ (fun z => v (splitEquiv m z))) z := by
    intro z; exact congrFun key z
  have hv : (fun z => v (splitEquiv m z)) =
      Sum.elim (fun x => v (splitFun m (.inl x))) (fun j => v (splitFun m (.inr j))) := by
    funext z; rcases z with z | z <;> rfl
  rw [Q_split, Q_split m b c v]
  simp only [hs, hv, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr, mulVec_zero, add_zero,
    zero_add, one_mulVec, hA, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, Pi.add_apply, Pi.zero_apply, mulVec_zero]

/-- Extension by the identity on a new hyperbolic plane, on the isometry group. -/
@[expose] noncomputable def embedGL (m : ℕ) (K : Type) [Field K] :
    Matrix.GeneralLinearGroup (Idx m) K →* Matrix.GeneralLinearGroup (Idx (m + 1)) K :=
  Units.map (blk m K)

theorem embedGL_injective (m : ℕ) (K : Type) [Field K] : Function.Injective (embedGL m K) := by
  intro A B h
  have h1 : blk m K A = blk m K B := by
    have := congrArg (fun x : Matrix.GeneralLinearGroup (Idx (m + 1)) K => x.val) h
    simpa [embedGL] using this
  have h2 : fromBlocks (A : Matrix (Idx m) (Idx m) K) 0 0 (1 : Matrix (Fin 2) (Fin 2) K) =
      fromBlocks (B : Matrix (Idx m) (Idx m) K) 0 0 1 := by
    have h4 := congrArg (fun N => N.submatrix (splitEquiv m) (splitEquiv m)) h1
    simpa [blk, Matrix.submatrix_submatrix] using h4
  have h3 := (fromBlocks_inj.1 h2).1
  exact Units.ext h3

/-- The isometry group of `Q m`. -/
abbrev Iso (m : ℕ) (K : Type) [Field K] (b c : K) : Subgroup (Matrix.GeneralLinearGroup (Idx m) K) :=
  CFSG.MatrixModel.isometryCore (Q m K b c)

theorem omega_eq (m : ℕ) (K : Type) [Field K] (b c : K) :
    OmegaM m K b c = ⁅Iso m K b c, Iso m K b c⁆ := rfl

theorem map_iso_le (m : ℕ) (K : Type) [Field K] (b c : K) :
    (Iso m K b c).map (embedGL m K) ≤ Iso (m + 1) K b c := by
  rw [Subgroup.map_le_iff_le_comap]
  refine Subgroup.closure_le _ |>.2 fun A hA => ?_
  refine Subgroup.subset_closure ?_
  intro v
  exact blk_isometry m b c _ hA v

/-- SUB-LEMMA 1: extension by the identity on a new hyperbolic plane embeds Ω⁻_{2m+2} into
Ω⁻_{2m+4}, injectively. -/
theorem exists_embed (m : ℕ) (K : Type) [Field K] (b c : K) :
    ∃ φ : OmegaM m K b c →* OmegaM (m + 1) K b c, Function.Injective φ := by
  have hle : (OmegaM m K b c).map (embedGL m K) ≤ OmegaM (m + 1) K b c := by
    rw [omega_eq, omega_eq, Subgroup.map_commutator]
    exact Subgroup.commutator_mono (map_iso_le m K b c) (map_iso_le m K b c)
  refine ⟨((embedGL m K).comp (OmegaM m K b c).subtype).codRestrict (OmegaM (m + 1) K b c)
    (fun x => hle ⟨x.1, x.2, rfl⟩), ?_⟩
  intro x y h
  have := congrArg Subtype.val h
  exact Subtype.ext (embedGL_injective m K this)

end CFSG.LeanEval.Ore.OmegaMinus
