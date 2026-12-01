module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Pair
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Transvection
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Unipotent
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Normal
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.AdaptedBasis
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.ChangeBasis

/-!
# Unipotents of index 2 have commutator width ≤ 2 (node `w-idx2`, W4)

`u = 1 + N`, `N² = 0`, `rank N = r`. In a basis `v_a, N v_a, z_c` (`a < r`) `u` is `J₂^{⊕ r} ⊕ 1`.
* `r = 2s`: `u ~ diag(X, X)`, `X = J₂^{⊕ s}`, and `X ~ X⁻¹` (conjugate by `diag(1,-1)`), so `u` is one
  commutator by `isCommProd_diag2_of_conj` (`Pair.lean`).
* `r = 2s+1`: `u = (even part) · (transvection)`, the transvection is one commutator
  (`isCommProd_trSL`, needs `card ≥ 3`).
-/

public section

namespace NikolovSegal.Quasisimple.Width

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- `u` is a unipotent matrix of index (at most) 2. -/
@[expose] def IndexTwo (u : Matrix ι ι K) : Prop := (u - 1) * (u - 1) = 0

/-- An index-2 matrix is an element of `SL`. -/
@[expose] def slOfIndexTwo (u : Matrix ι ι K) (h : IndexTwo u) : SpecialLinearGroup ι K :=
  ⟨u, by
    have := det_one_add_of_isNilpotent (u - 1) (isNilpotent_of_mul_self_eq_zero h)
    simpa using this⟩

theorem slOfIndexTwo_coe (u : Matrix ι ι K) (h : IndexTwo u) :
    ((slOfIndexTwo u h : SpecialLinearGroup ι K) : Matrix ι ι K) = u := rfl

/-- Reordering equivalence from the model index type to the index type of `exists_adapted_basis_aux`. -/
@[expose] def kapEquiv (s ε z : ℕ) :
    Kap s ε z ≃ (((Fin s ⊕ Fin s) ⊕ Fin ε) ⊕ ((Fin s ⊕ Fin s) ⊕ Fin ε)) ⊕ Fin z where
  toFun
    | .inl (.inl (.inl x)) => .inl (.inl (.inl (.inl x)))
    | .inl (.inl (.inr x)) => .inl (.inr (.inl (.inl x)))
    | .inl (.inr (.inl x)) => .inl (.inl (.inl (.inr x)))
    | .inl (.inr (.inr x)) => .inl (.inr (.inl (.inr x)))
    | .inr (.inl (.inl e)) => .inl (.inl (.inr e))
    | .inr (.inl (.inr e)) => .inl (.inr (.inr e))
    | .inr (.inr c) => .inr c
  invFun
    | .inl (.inl (.inl (.inl x))) => .inl (.inl (.inl x))
    | .inl (.inr (.inl (.inl x))) => .inl (.inl (.inr x))
    | .inl (.inl (.inl (.inr x))) => .inl (.inr (.inl x))
    | .inl (.inr (.inl (.inr x))) => .inl (.inr (.inr x))
    | .inl (.inl (.inr e)) => .inr (.inl (.inl e))
    | .inl (.inr (.inr e)) => .inr (.inl (.inr e))
    | .inr c => .inr (.inr c)
  left_inv := by rintro (((x | x) | (x | x)) | ((e | e) | c)) <;> rfl
  right_inv := by rintro (((((x | x) | e)) | (((x | x) | e))) | c) <;> rfl

set_option maxHeartbeats 1000000 in
/-- **W4.** A unipotent of index 2 in `SL_ι(K)` with `|ι| ≥ 3` is a product of two commutators. -/
theorem isCommProd_two_of_indexTwo (hι : 3 ≤ Fintype.card ι) (u : SpecialLinearGroup ι K)
    (hu : IndexTwo (u : Matrix ι ι K)) : IsCommProd 2 u := by
  classical
  set N : Matrix ι ι K := (u : Matrix ι ι K) - 1 with hN
  have hNN : N * N = 0 := hu
  let f : (ι → K) →ₗ[K] (ι → K) := Matrix.toLin' N
  have hf : ∀ x, f (f x) = 0 := by
    intro x
    simp only [f, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hNN, Matrix.zero_mulVec]
  let r := Module.finrank K (LinearMap.range f)
  let s := r / 2
  let ε := r % 2
  have hε : ε ≤ 1 := by omega
  have hr : r = s + s + ε := by omega
  let α := (Fin s ⊕ Fin s) ⊕ Fin ε
  have hα : Fintype.card α = r := by simp only [α, Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨z, b, h1, h2, h3⟩ := exists_adapted_basis_aux f hf α hα
  let e₁ := kapEquiv s ε z
  let b' : Module.Basis (Kap s ε z) K (ι → K) := b.reindex e₁.symm
  have hb' : ∀ k, b' k = b (e₁ k) := by intro k; simp [b', Module.Basis.reindex_apply]
  have hf1 : ∀ x, f (b' (.inl (.inl (.inl x)))) = b' (.inl (.inl (.inr x))) := fun x => by
    rw [hb', hb']; exact h1 (.inl (.inl x))
  have hf2 : ∀ x, f (b' (.inl (.inr (.inl x)))) = b' (.inl (.inr (.inr x))) := fun x => by
    rw [hb', hb']; exact h1 (.inl (.inr x))
  have hf3 : ∀ e, f (b' (.inr (.inl (.inl e)))) = b' (.inr (.inl (.inr e))) := fun e => by
    rw [hb', hb']; exact h1 (.inr e)
  have hf4 : ∀ x, f (b' (.inl (.inl (.inr x)))) = 0 := fun x => by
    rw [hb']; exact h2 (.inl (.inl x))
  have hf5 : ∀ x, f (b' (.inl (.inr (.inr x)))) = 0 := fun x => by
    rw [hb']; exact h2 (.inl (.inr x))
  have hf6 : ∀ e, f (b' (.inr (.inl (.inr e)))) = 0 := fun e => by
    rw [hb']; exact h2 (.inr e)
  have hf7 : ∀ c, f (b' (.inr (.inr c))) = 0 := fun c => by
    rw [hb']; exact h3 c
  have hmat : LinearMap.toMatrix b' b' (Matrix.toLin' (u : Matrix ι ι K)) =
      ((model s ε z : SpecialLinearGroup (Kap s ε z) K) : Matrix (Kap s ε z) (Kap s ε z) K) := by
    have hlin : ∀ j, Matrix.toLin' (u : Matrix ι ι K) (b' j) = b' j + f (b' j) := by
      intro j
      have hu1 : (u : Matrix ι ι K) = 1 + N := by rw [hN]; abel
      simp [hu1, f, Matrix.toLin'_apply, Matrix.add_mulVec]
    ext i j
    rw [LinearMap.toMatrix_apply, hlin]
    rcases j with ((x | x) | (x | x)) | ((e | e) | c)
    · rw [hf1, map_add, Finsupp.add_apply, Module.Basis.repr_self, Module.Basis.repr_self]
      rcases i with ((i | i) | (i | i)) | ((i | i) | i) <;>
        simp [model, modelEven, modelOdd, diag2_coe, blockLower_coe, Matrix.one_apply,
          Finsupp.single_apply] <;>
        first | exact if_congr eq_comm rfl rfl | skip
    · rw [hf4, add_zero, Module.Basis.repr_self]
      rcases i with ((i | i) | (i | i)) | ((i | i) | i) <;>
        simp [model, modelEven, modelOdd, diag2_coe, blockLower_coe, Matrix.one_apply,
          Finsupp.single_apply] <;>
        first | exact if_congr eq_comm rfl rfl | skip
    · rw [hf2, map_add, Finsupp.add_apply, Module.Basis.repr_self, Module.Basis.repr_self]
      rcases i with ((i | i) | (i | i)) | ((i | i) | i) <;>
        simp [model, modelEven, modelOdd, diag2_coe, blockLower_coe, Matrix.one_apply,
          Finsupp.single_apply] <;>
        first | exact if_congr eq_comm rfl rfl | skip
    · rw [hf5, add_zero, Module.Basis.repr_self]
      rcases i with ((i | i) | (i | i)) | ((i | i) | i) <;>
        simp [model, modelEven, modelOdd, diag2_coe, blockLower_coe, Matrix.one_apply,
          Finsupp.single_apply] <;>
        first | exact if_congr eq_comm rfl rfl | skip
    · rw [hf3, map_add, Finsupp.add_apply, Module.Basis.repr_self, Module.Basis.repr_self]
      rcases i with ((i | i) | (i | i)) | ((i | i) | i) <;>
        simp [model, modelEven, modelOdd, diag2_coe, blockLower_coe, Matrix.one_apply,
          Finsupp.single_apply] <;>
        first | exact if_congr eq_comm rfl rfl | skip
    · rw [hf6, add_zero, Module.Basis.repr_self]
      rcases i with ((i | i) | (i | i)) | ((i | i) | i) <;>
        simp [model, modelEven, modelOdd, diag2_coe, blockLower_coe, Matrix.one_apply,
          Finsupp.single_apply] <;>
        first | exact if_congr eq_comm rfl rfl | skip
    · rw [hf7, add_zero, Module.Basis.repr_self]
      rcases i with ((i | i) | (i | i)) | ((i | i) | i) <;>
        simp [model, modelEven, modelOdd, diag2_coe, blockLower_coe, Matrix.one_apply,
          Finsupp.single_apply] <;>
        first | exact if_congr eq_comm rfl rfl | skip
  have hcardκ : Fintype.card (Kap s ε z) = Fintype.card ι := by
    have := Module.finrank_eq_card_basis b'
    rw [Module.finrank_fintype_fun_eq_card] at this
    exact this.symm
  let e₂ : Kap s ε z ≃ ι := Fintype.equivOfCardEq hcardκ
  let b'' : Module.Basis ι K (ι → K) := b'.reindex e₂
  have hmat2 : LinearMap.toMatrix b'' b'' (Matrix.toLin' (u : Matrix ι ι K)) =
      ((slReindex e₂ (model s ε z) : SpecialLinearGroup ι K) : Matrix ι ι K) := by
    ext i j
    rw [LinearMap.toMatrix_apply, slReindex_coe, Matrix.reindex_apply, Matrix.submatrix_apply,
      Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply]
    have := congrFun (congrFun hmat (e₂.symm i)) (e₂.symm j)
    rw [LinearMap.toMatrix_apply] at this
    exact this
  obtain ⟨Q, hQ⟩ := exists_slConj_of_basis u _ b'' hmat2
  have hc : IsCommProd 2 (model s ε z : SpecialLinearGroup (Kap s ε z) K) :=
    isCommProd_model s ε z hε (by rw [hcardκ]; exact hι)
  rw [hQ]
  exact isCommProd_slConj (hc.map (slReindex e₂).toMonoidHom) Q

end NikolovSegal.Quasisimple.Width
