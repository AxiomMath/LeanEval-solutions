module

public import LeanEval.Ore.Lie.PSU.Small.Cell4

/-!
# Cell lemma for `SU_{2m}` (S-P1, even `n`)

Every `g ∈ U_{2m}(σ)` is conjugate by an element of `SU_{2m}(σ)` (a lower-unipotent element of
the opposite radical) to an element whose bottom-right `m × m` block (`W' → W'`) is invertible,
i.e. `g' W' ∩ W = 0`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K}

/-- a nonzero `c` with `σ c = -c` exists as soon as `σ` is an involution different from `id`. -/
theorem exists_skew_const (hσ : ∀ x, σ (σ x) = x) (hne : ∃ x, σ x ≠ x) :
    ∃ c : K, c ≠ 0 ∧ σ c = -c := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨x - σ x, sub_ne_zero.2 (Ne.symm hx), ?_⟩
  simp [hσ]

theorem cell_even (hσ : ∀ x, σ (σ x) = x) (c : K) (hc0 : c ≠ 0) (hc : σ c = -c) {m : ℕ}
    (g : GL (Fin (m + m)) K) (hg : g ∈ Un σ (m + m)) :
    ∃ z ∈ SUn σ (m + m),
      IsUnit (toBlocks₂₂ (rr K m ((z * g * z⁻¹ : GL (Fin (m + m)) K) :
        Matrix (Fin (m + m)) (Fin (m + m)) K))) := by
  have hu : IsUnit (rr K m (g : Matrix (Fin (m + m)) (Fin (m + m)) K)) :=
    g.isUnit.map (rr K m)
  have hg' : adjM σ (rr K m (g : Matrix (Fin (m + m)) (Fin (m + m)) K)) * Jb K (Jm K m) *
      rr K m (g : Matrix (Fin (m + m)) (Fin (m + m)) K) = Jb K (Jm K m) := by
    rw [← rr_Jn, ← rr_adj, ← map_mul, ← map_mul]
    exact congrArg (rr K m) hg
  obtain ⟨Z, hZ, hZu⟩ := cell_block hσ c hc0 hc (Jm K m) (adjM_Jm m) (Jm_mul_Jm m) _ hu hg'
  set zf : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K := fromBlocks 1 0 Z 1 with hzf
  set zi : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K := fromBlocks 1 0 (-Z) 1 with hzi
  have h1 : zf * zi = 1 := by simp [hzf, hzi, fromBlocks_multiply]
  have h2 : zi * zf = 1 := by simp [hzf, hzi, fromBlocks_multiply]
  have e1 : (rr K m).symm zf * (rr K m).symm zi = 1 := by rw [← map_mul, h1, map_one]
  have e2 : (rr K m).symm zi * (rr K m).symm zf = 1 := by rw [← map_mul, h2, map_one]
  let z : GL (Fin (m + m)) K := ⟨(rr K m).symm zf, (rr K m).symm zi, e1, e2⟩
  have hzrr : rr K m (z : Matrix (Fin (m + m)) (Fin (m + m)) K) = zf := by simp [z]
  have hzirr : rr K m ((z⁻¹ : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) = zi := by
    have : ((z⁻¹ : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) =
      (rr K m).symm zi := rfl
    rw [this]; simp
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · show adjN σ _ * Jn (m + m) * _ = Jn (m + m)
    apply (rr K m).injective
    rw [map_mul, map_mul, rr_adj, rr_Jn]
    change adjM σ (rr K m ((z : Matrix (Fin (m + m)) (Fin (m + m)) K))) * _ *
      rr K m ((z : Matrix (Fin (m + m)) (Fin (m + m)) K)) = _
    rw [hzrr]
    simp only [hzf, Jb, adjM_fromBlocks, adjM_one, adjM_zero, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, zero_add,
      add_zero, fromBlocks_inj]
    exact ⟨by rw [add_comm]; exact hZ, trivial, trivial, trivial⟩
  · show (z : Matrix (Fin (m + m)) (Fin (m + m)) K).det = 1
    have : (z : Matrix (Fin (m + m)) (Fin (m + m)) K) = (rr K m).symm zf := rfl
    rw [this]
    have h : (rr K m).symm zf = Matrix.reindex (eqv m).symm (eqv m).symm zf := by
      simp [rr, Matrix.reindexAlgEquiv_symm, Matrix.reindexAlgEquiv_apply]
    rw [h, Matrix.det_reindex_self, hzf, Matrix.det_fromBlocks_zero₁₂]; simp
  · rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hzrr, hzirr]
    obtain ⟨A, B, C, D, hABCD⟩ : ∃ A B C D, rr K m (g : Matrix (Fin (m + m)) (Fin (m + m)) K) =
        fromBlocks A B C D :=
      ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
    rw [hABCD] at hZu ⊢
    simp only [hzf, hzi, fromBlocks_multiply, toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₁₂] at hZu ⊢
    simpa [add_comm] using hZu

end CFSG.LeanEval.Ore.SUn.Cell
