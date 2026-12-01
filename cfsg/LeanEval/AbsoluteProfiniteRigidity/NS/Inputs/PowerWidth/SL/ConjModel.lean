module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.IndexTwo

/-!
# Index-2 unipotents are conjugate to the model (helper for `pw-idx2`)

The first half of the proof of `isCommProd_two_of_indexTwo`, with the model element returned.
-/

public section

namespace NikolovSegal.PowerWidth

open NikolovSegal.Quasisimple.Width Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

set_option maxHeartbeats 1000000 in
/-- An index-2 unipotent is `SL`-conjugate (up to `GL`) to the reindexed model element. -/
theorem exists_conj_model (u : SpecialLinearGroup ι K) (hu : IndexTwo (u : Matrix ι ι K)) :
    ∃ (s ε z : ℕ) (_ : ε ≤ 1) (e : Kap s ε z ≃ ι) (Q : (Matrix ι ι K)ˣ),
      u = slConj Q (slReindex e (model s ε z)) := by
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
  exact ⟨s, ε, z, hε, e₂, Q, hQ⟩

end NikolovSegal.PowerWidth
