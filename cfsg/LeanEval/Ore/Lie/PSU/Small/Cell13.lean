module

public import LeanEval.Ore.Lie.PSU.Small.Cell12

/-!
# Cell lemma for `SU_{2m+1}` (S-P1, odd `n`): assembly
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K}

theorem cell_odd (hσ : ∀ x, σ (σ x) = x) (hne : ∃ x, σ x ≠ x) {m : ℕ}
    (g : GL (Fin (m + 1 + m)) K) (hg : g ∈ Un σ (m + 1 + m)) :
    ∃ z ∈ SUn σ (m + 1 + m),
      IsUnit (toBlocks₂₂ (rrO K m ((z * g * z⁻¹ : GL (Fin (m + 1 + m)) K) :
        Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K))) := by
  obtain ⟨c, hc0, hc⟩ := exists_skew_const hσ hne
  obtain ⟨a, ha⟩ := exists_trace_one hσ hne
  have hu : IsUnit (rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) :=
    g.isUnit.map (rrO K m)
  have hg' : adjM σ (rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) *
      Jo σ (Qo K (Fin m)) (Xo (Jm K m)) *
      rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) =
      Jo σ (Qo K (Fin m)) (Xo (Jm K m)) := by
    rw [← rrO_Jn, ← rrO_adj, ← map_mul, ← map_mul]
    exact congrArg (rrO K m) hg
  obtain ⟨g11, g12, g21, g22, hgb⟩ : ∃ g11 g12 g21 g22,
      rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = fromBlocks g11 g12 g21 g22 :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  rw [hgb] at hu hg'
  have hiso := isotropy _ _ g11 g12 g21 g22 hg'
  obtain ⟨B, e, hBe⟩ : ∃ B e, g12 = fromRows B e := ⟨_, _, (fromRows_toRows g12).symm⟩
  rw [hBe, L1] at hiso
  rw [adjM_Jm] at hiso
  have hinj : ∀ x : Fin m → K, B.mulVec x = 0 → e.mulVec x = 0 → g22.mulVec x = 0 → x = 0 := by
    intro x h1 h2 h3
    have : (Sum.elim (0 : (Fin m ⊕ Fin 1) → K) x) = 0 := by
      apply unit_mulVec_inj hu
      ext (i | i)
      · simp [fromBlocks_mulVec, hBe, fromRows_mulVec, h1, h2]
      · simp [fromBlocks_mulVec, h3]
    funext i; simpa using congrFun this (Sum.inr i)
  obtain ⟨v, Z, hZ, hZu⟩ := odd_main hσ c hc0 hc a ha (Jm K m) (adjM_Jm m) (Jm_mul_Jm m) B g22 e
    (by rw [adjM_Jm]; exact hiso) hinj
  set w : Matrix (Fin m) (Fin 1) K := -(Jm K m * adjM σ v) with hw
  set zf : Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) K :=
    fromBlocks (Uo v) 0 (Yo Z w) 1 with hzf
  set zi : Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) K :=
    fromBlocks (Uo (-v)) 0 (-(Yo Z w * Uo (-v))) (1 : Matrix (Fin m) (Fin m) K) with hzi
  obtain ⟨h1, h2⟩ := z_mul_inv (Uo v) (Uo (-v)) (Yo Z w) (Uo_inv v).1 (Uo_inv v).2
  have e1 : (rrO K m).symm zf * (rrO K m).symm zi = 1 := by rw [← map_mul, h1, map_one]
  have e2 : (rrO K m).symm zi * (rrO K m).symm zf = 1 := by rw [← map_mul, h2, map_one]
  let z : GL (Fin (m + 1 + m)) K := ⟨(rrO K m).symm zf, (rrO K m).symm zi, e1, e2⟩
  have hzrr : rrO K m (z : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = zf := by simp [z]
  have hzirr : rrO K m ((z⁻¹ : GL (Fin (m + 1 + m)) K) :
      Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = zi := by
    have : ((z⁻¹ : GL (Fin (m + 1 + m)) K) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) =
      (rrO K m).symm zi := rfl
    rw [this]; simp
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · show adjN σ _ * Jn (m + 1 + m) * _ = Jn (m + 1 + m)
    apply (rrO K m).injective
    rw [map_mul, map_mul, rrO_adj, rrO_Jn (σ := σ)]
    change adjM σ (rrO K m ((z : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K))) * _ *
      rrO K m ((z : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) = _
    rw [hzrr]
    exact z_unitary hσ _ _ _ _ (Uo_X _ _) (Uo_Q hσ _ (adjM_Jm m) (Jm_mul_Jm m) v Z hZ)
  · show (z : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K).det = 1
    have : (z : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = (rrO K m).symm zf := rfl
    rw [this]
    have h : (rrO K m).symm zf = Matrix.reindex (eqvO m).symm (eqvO m).symm zf := by
      simp [rrO, Matrix.reindexAlgEquiv_symm, Matrix.reindexAlgEquiv_apply]
    rw [h, Matrix.det_reindex_self, hzf, Matrix.det_fromBlocks_zero₁₂, Uo_det]; simp
  · rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hzrr, hzirr, hgb, hzf, hzi,
      (conj_blocks _ _ _ _ _ _ _).1, hBe, Yo_mul]
    simpa [hw, add_comm] using hZu

end CFSG.LeanEval.Ore.SUn.Cell
