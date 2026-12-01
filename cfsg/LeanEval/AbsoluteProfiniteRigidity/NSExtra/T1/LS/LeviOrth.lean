module

public import CFSG.Open.StatedDefs
public import CFSG.Adapters.SpecialLinearPerfect

/-!
# Levi embeddings `SL_k(K) → PSp_2n(K), PΩ_2n+1(K), PΩ^±_2n(K)`

The map `A ↦ diag(A, (A⁻¹)ᵀ, 1)` is an injective homomorphism `SL_k(K) →* GL ι K`
preserving the symplectic form and the quadratic forms of the stated models.

## Main results

* `leviHom`, `leviHom0`: the Levi embeddings and their action on coordinates.
* `leviHom0_mem_sp`: the image lies in the symplectic group.

## Blueprint

Node `LS-Levi` of `BLUEPRINT.md`; used by `LS/Classical.lean` (node `LS-cl`).

## References

* V. Landazuri, G. Seitz, J. Algebra 32 (1974).
* P. Kleidman, M. Liebeck, *The subgroup structure of the finite classical groups* (Levi
  subgroups of classical groups).
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

open Matrix CFSG.Open

section Levi

variable {K : Type} [Field K] {k : ℕ}

/-- `A ↦ (A⁻¹)ᵀ` as a monoid hom into matrices. -/
def invTransHom (k : ℕ) (K : Type) [Field K] :
    SpecialLinearGroup (Fin k) K →* Matrix (Fin k) (Fin k) K where
  toFun A := (SpecialLinearGroup.coeMonoidHom A⁻¹)ᵀ
  map_one' := by simp
  map_mul' A B := by
    simp only [_root_.mul_inv_rev, map_mul, transpose_mul]

/-- Block-diagonal sum of two matrix homomorphisms. -/
def blkHom {G : Type*} [Group G] {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (f : G →* Matrix a a K) (g : G →* Matrix b b K) :
    G →* Matrix (a ⊕ b) (a ⊕ b) K where
  toFun x := fromBlocks (f x) 0 0 (g x)
  map_one' := by simp
  map_mul' x y := by simp [fromBlocks_multiply]

/-- The Levi hom `A ↦ diag(A, (A⁻¹)ᵀ, 1_E)` into `GL`. -/
def leviHom (k : ℕ) (K : Type) [Field K] (E : Type) [Fintype E] [DecidableEq E] :
    SpecialLinearGroup (Fin k) K →* GL (Fin k ⊕ Fin k ⊕ E) K :=
  MonoidHom.toHomUnits (blkHom SpecialLinearGroup.coeMonoidHom
    (blkHom (invTransHom k K) (1 : SpecialLinearGroup (Fin k) K →* Matrix E E K)))

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The underlying matrix of `leviHom A` is the block matrix `diag(A, (A⁻¹)ᵀ, 1)`. -/
lemma coe_leviHom (A : SpecialLinearGroup (Fin k) K) :
    (leviHom k K E A).val =
      fromBlocks (SpecialLinearGroup.coeMonoidHom A) 0 0
        (fromBlocks (SpecialLinearGroup.coeMonoidHom A⁻¹)ᵀ 0 0 1) :=
  rfl

/-- First-block coordinates of `leviHom A` applied to a vector. -/
lemma leviHom_mulVec_inl (A : SpecialLinearGroup (Fin k) K) (v : Fin k ⊕ Fin k ⊕ E → K)
    (i : Fin k) :
    ((leviHom k K E A).val *ᵥ v) (Sum.inl i) =
      ((SpecialLinearGroup.coeMonoidHom A) *ᵥ (fun j => v (Sum.inl j))) i := by
  rw [coe_leviHom]
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- Second-block coordinates of `leviHom A` applied to a vector. -/
lemma leviHom_mulVec_inr_inl (A : SpecialLinearGroup (Fin k) K) (v : Fin k ⊕ Fin k ⊕ E → K)
    (i : Fin k) :
    ((leviHom k K E A).val *ᵥ v) (Sum.inr (Sum.inl i)) =
      ((SpecialLinearGroup.coeMonoidHom A⁻¹)ᵀ *ᵥ
        (fun j => v (Sum.inr (Sum.inl j)))) i := by
  rw [coe_leviHom]
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- `leviHom A` fixes the coordinates of the trailing block `E`. -/
lemma leviHom_mulVec_inr_inr (A : SpecialLinearGroup (Fin k) K) (v : Fin k ⊕ Fin k ⊕ E → K)
    (e : E) :
    ((leviHom k K E A).val *ᵥ v) (Sum.inr (Sum.inr e)) = v (Sum.inr (Sum.inr e)) := by
  rw [coe_leviHom]
  simp [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- The pairing of `A x` with `(A⁻¹)ᵀ y` equals the pairing of `x` with `y`. -/
lemma dot_levi (A : SpecialLinearGroup (Fin k) K) (x y : Fin k → K) :
    ((SpecialLinearGroup.coeMonoidHom A) *ᵥ x) ⬝ᵥ
      ((SpecialLinearGroup.coeMonoidHom A⁻¹)ᵀ *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    ← map_mul, inv_mul_cancel, map_one, one_mulVec]


/-- The two-block Levi hom `A ↦ diag(A, (A⁻¹)ᵀ)` into `GL`. -/
def leviHom0 (k : ℕ) (K : Type) [Field K] :
    SpecialLinearGroup (Fin k) K →* GL (Fin k ⊕ Fin k) K :=
  MonoidHom.toHomUnits (blkHom SpecialLinearGroup.coeMonoidHom (invTransHom k K))

/-- The underlying matrix of `leviHom0 A` is the block matrix `diag(A, (A⁻¹)ᵀ)`. -/
lemma coe_leviHom0 (A : SpecialLinearGroup (Fin k) K) :
    (leviHom0 k K A).val =
      fromBlocks (SpecialLinearGroup.coeMonoidHom A) 0 0 (SpecialLinearGroup.coeMonoidHom A⁻¹)ᵀ :=
  rfl

/-- First-block coordinates of `leviHom0 A` applied to a vector. -/
lemma leviHom0_mulVec_inl (A : SpecialLinearGroup (Fin k) K) (v : Fin k ⊕ Fin k → K)
    (i : Fin k) :
    ((leviHom0 k K A).val *ᵥ v) (Sum.inl i) =
      ((SpecialLinearGroup.coeMonoidHom A) *ᵥ (fun j => v (Sum.inl j))) i := by
  rw [coe_leviHom0]
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- Second-block coordinates of `leviHom0 A` applied to a vector. -/
lemma leviHom0_mulVec_inr (A : SpecialLinearGroup (Fin k) K) (v : Fin k ⊕ Fin k → K)
    (i : Fin k) :
    ((leviHom0 k K A).val *ᵥ v) (Sum.inr i) =
      ((SpecialLinearGroup.coeMonoidHom A⁻¹)ᵀ *ᵥ (fun j => v (Sum.inr j))) i := by
  rw [coe_leviHom0]
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- `leviHom0 A` preserves the standard symplectic form `[[0,1],[-1,0]]`. -/
lemma leviHom0_mem_sp (A : SpecialLinearGroup (Fin k) K) :
    (leviHom0 k K A).val.transpose * (fromBlocks 0 1 (-1) 0 : Matrix (Fin k ⊕ Fin k) _ K) *
      (leviHom0 k K A).val = fromBlocks 0 1 (-1) 0 := by
  have h1 : (SpecialLinearGroup.coeMonoidHom A⁻¹)ᵀ ᵀ * 1 = (SpecialLinearGroup.coeMonoidHom A⁻¹) := by
    simp
  have h2 : (SpecialLinearGroup.coeMonoidHom A)ᵀ * (SpecialLinearGroup.coeMonoidHom A⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, ← map_mul, inv_mul_cancel, map_one, transpose_one]
  have h3 : (SpecialLinearGroup.coeMonoidHom A⁻¹) * (SpecialLinearGroup.coeMonoidHom A) = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [coe_leviHom0]
  generalize SpecialLinearGroup.coeMonoidHom A = X at *
  generalize SpecialLinearGroup.coeMonoidHom A⁻¹ = Y at *
  simp [fromBlocks_transpose, fromBlocks_multiply, h2, h3]

/-- A homomorphism from a group `G` into `GL ι K` whose image has an off-diagonal nonzero
entry yields a nontrivial hom into `StatedProj H`, provided its range is in `H`. -/
lemma exists_ne_one_hom_proj {ι : Type} [Fintype ι] [DecidableEq ι] (H : Subgroup (GL ι K))
    {G : Type*} [Group G] (L : G →* GL ι K) (hL : L.range ≤ H) (g : G) (a b : ι) (hab : a ≠ b)
    (hg : (L g).val a b ≠ 0) :
    ∃ φ : G →* StatedProj H, φ ≠ 1 := by
  refine ⟨(QuotientGroup.mk' _).comp (L.codRestrict H fun x => hL ⟨x, rfl⟩), ?_⟩
  intro h
  have h1 := DFunLike.congr_fun h g
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, MonoidHom.one_apply] at h1
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h1
  obtain ⟨c, hc⟩ := h1
  apply hg
  have := congrArg (fun M : GL ι K => M.val a b) hc
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, hab] at this
  simpa using this.symm

/-- For `k ≥ 2` there is `g ∈ SL_k(K)` with a nonzero off-diagonal entry. -/
lemma levi_nontriv_entry (hk : 2 ≤ k) :
    ∃ (g : SpecialLinearGroup (Fin k) K) (a b : Fin k), a ≠ b ∧
      SpecialLinearGroup.coeMonoidHom g a b ≠ 0 := by
  have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  exact ⟨SpecialLinearGroup.transvection h01 (1 : K), _, _, h01, by
    simp [SpecialLinearGroup.transvection_coe, Matrix.single_apply, h01]⟩


/-- Perfect `G` mapping into isometries maps into `Ω`. -/
lemma range_le_commutator {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    {Q : (ι → K) → K}
    {G : Type*} [Group G] (hG : Group.IsPerfect G) (L : G →* GL ι K)
    (hL : ∀ x v, Q (Matrix.mulVec (L x).val v) = Q v) :
    L.range ≤ ⁅CFSG.MatrixModel.isometryCore Q, CFSG.MatrixModel.isometryCore Q⁆ := by
  have h1 : L.range ≤ CFSG.MatrixModel.isometryCore Q := by
    rintro _ ⟨x, rfl⟩
    exact Subgroup.subset_closure (hL x)
  have h3 : ⁅(⊤ : Subgroup G), ⊤⁆ = ⊤ := hG.commutator_eq_top
  rw [MonoidHom.range_eq_map, ← h3, Subgroup.map_commutator]
  exact Subgroup.commutator_mono (by rwa [← MonoidHom.range_eq_map]) (by rwa [← MonoidHom.range_eq_map])

end Levi

/-- The Levi map `SL_n(K) → PSp_2n(K)` is nontrivial. -/
theorem exists_SL_hom_statedSp (n : ℕ) (hn : 2 ≤ n) (K : Type) [Field K] [Fintype K] :
    ∃ φ : Matrix.SpecialLinearGroup (Fin n) K →* StatedProj (StatedSp n K), φ ≠ 1 := by
  obtain ⟨g, a, b, hab, hg⟩ := levi_nontriv_entry (K := K) hn
  refine exists_ne_one_hom_proj _ (leviHom0 n K) ?_ g (Sum.inl a) (Sum.inl b) (by simpa using hab) ?_
  · rintro _ ⟨A, rfl⟩
    apply Subgroup.subset_closure
    exact leviHom0_mem_sp A
  · rw [coe_leviHom0]; simpa using hg


/-- The Levi map `SL_n(K) → PΩ⁺_2n(K)` is nontrivial. -/
theorem exists_SL_hom_statedOmegaPlus (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Fintype K]
    (_hK : 4 ≤ Fintype.card K ∨ 4 ≤ n) :
    ∃ φ : Matrix.SpecialLinearGroup (Fin n) K →* StatedProj (StatedOmega (StatedQuadPlus n K)),
      φ ≠ 1 := by
  obtain ⟨g, a, b, hab, hg⟩ := levi_nontriv_entry (K := K) (k := n) (by omega)
  refine exists_ne_one_hom_proj _ (leviHom0 n K) ?_ g (Sum.inl a) (Sum.inl b) (by simpa using hab) ?_
  · exact range_le_commutator (CFSG.ClassicalModels.specialLinear_isPerfect_of_three_le hn) _
      (fun x v => by
        simp only [StatedQuadPlus, CFSG.MatrixModel.plusQuadCore]
        simp only [leviHom0_mulVec_inl, leviHom0_mulVec_inr]
        exact dot_levi x _ _)
  · rw [coe_leviHom0]; simpa using hg

/-- The Levi map `SL_n(K) → PΩ_2n+1(K)` is nontrivial. -/
theorem exists_SL_hom_statedOmegaOdd (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Fintype K]
    (_hK : 4 ≤ Fintype.card K ∨ 4 ≤ n) :
    ∃ φ : Matrix.SpecialLinearGroup (Fin n) K →* StatedProj (StatedOmega (StatedQuadOdd n K)),
      φ ≠ 1 := by
  obtain ⟨g, a, b, hab, hg⟩ := levi_nontriv_entry (K := K) (k := n) (by omega)
  refine exists_ne_one_hom_proj _ (leviHom n K Unit) ?_ g (Sum.inl a) (Sum.inl b)
    (by simpa using hab) ?_
  · exact range_le_commutator (CFSG.ClassicalModels.specialLinear_isPerfect_of_three_le hn) _
      (fun x v => by
        simp only [StatedQuadOdd]
        simp only [leviHom_mulVec_inl, leviHom_mulVec_inr_inl, leviHom_mulVec_inr_inr]
        exact congrArg (· + _) (dot_levi x _ _))
  · rw [coe_leviHom]; simpa using hg

/-- The Levi map `SL_{n-1}(K) → PΩ⁻_2n(K)` is nontrivial. -/
theorem exists_SL_hom_statedOmegaMinus (n : ℕ) (hn : 4 ≤ n) (K : Type) [Field K] [Fintype K]
    (b c : K) (_hK : 4 ≤ Fintype.card K ∨ 4 ≤ n) :
    ∃ φ : Matrix.SpecialLinearGroup (Fin (n - 1)) K →*
      StatedProj (StatedOmega (StatedQuadMinus n K b c)), φ ≠ 1 := by
  obtain ⟨g, a, b', hab, hg⟩ := levi_nontriv_entry (K := K) (k := n - 1) (by omega)
  refine exists_ne_one_hom_proj _ (leviHom (n - 1) K (Fin 2)) ?_ g (Sum.inl a) (Sum.inl b')
    (by simpa using hab) ?_
  · exact range_le_commutator
      (CFSG.ClassicalModels.specialLinear_isPerfect_of_three_le (by omega)) _
      (fun x v => by
        simp only [StatedQuadMinus, CFSG.MatrixModel.minusQuadCore]
        simp only [leviHom_mulVec_inl, leviHom_mulVec_inr_inl, leviHom_mulVec_inr_inr]
        exact congrArg (· + _ + _ + _) (dot_levi x _ _))
  · rw [coe_leviHom]; simpa using hg

end NikolovSegal.KeyThm.T1
