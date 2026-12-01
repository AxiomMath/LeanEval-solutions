module

public import LeanEval.Ore.Lie.ExcResidue.ChainUnip
public import LeanEval.Ore.Lie.ExcSmall.LeviInst

/-!
# Glue for the `q = 4` route: `J`-torus inside `π.range`, and `ω = ṅ_w` inverts `π S`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LocalAnalysis.ComponentInitial

variable {τ : Tag} {K : Type} [Field K] {m : ℕ} {node : Fin m → Fin τ.rank}
  {ε₀ : Fin (m + 1) → Fin (m + 1) → ℤ}
  {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}

theorem pathRoot_castSucc_succ (a : Fin m) :
    pathRoot node a.castSucc a.succ = Pi.single (node a) 1 := by
  classical
  have h : (a.castSucc : Fin (m + 1)) < a.succ := Fin.castSucc_lt_succ
  unfold pathRoot
  rw [if_pos h, Finset.sum_eq_single a]
  · simp
  · intro l _ hl
    have : ¬ (a.castSucc.val ≤ l.val ∧ l.val < a.succ.val) := by
      simp only [Fin.coe_castSucc, Fin.val_succ]
      intro ⟨h1, h2⟩
      exact hl (Fin.ext (by omega))
    rw [if_neg this]
  · simp

theorem pathRoot_succ_castSucc (a : Fin m) :
    pathRoot node a.succ a.castSucc = -Pi.single (node a) 1 := by
  rw [pathRoot_neg node (Fin.castSucc_lt_succ (i := a)).ne, pathRoot_castSucc_succ]

theorem torusElt_mem_range (hπ : PathHomSpec node ε₀ π) (a : Fin m) (u : Kˣ) :
    torusElt τ K (node a) u ∈ π.range := by
  have hne : (a.castSucc : Fin (m + 1)) ≠ a.succ := (Fin.castSucc_lt_succ (i := a)).ne
  have hne' : (a.succ : Fin (m + 1)) ≠ a.castSucc := hne.symm
  have hx : ∀ c, xUnit τ K (node a) c ∈ π.range := by
    intro c
    rcases hπ.1 a.castSucc a.succ with he | he
    · exact ⟨Matrix.SpecialLinearGroup.transvection hne c, by
        rw [hπ.2 _ _ hne, ← pinnedX_single, pathRoot_castSucc_succ, he]; simp⟩
    · exact ⟨Matrix.SpecialLinearGroup.transvection hne (-c), by
        rw [hπ.2 _ _ hne, ← pinnedX_single, pathRoot_castSucc_succ, he]; simp⟩
  have hy : ∀ c, yUnit τ K (node a) c ∈ π.range := by
    intro c
    rcases hπ.1 a.succ a.castSucc with he | he
    · exact ⟨Matrix.SpecialLinearGroup.transvection hne' c, by
        rw [hπ.2 _ _ hne', ← pinnedX_neg_single, pathRoot_succ_castSucc, he]; simp⟩
    · exact ⟨Matrix.SpecialLinearGroup.transvection hne' (-c), by
        rw [hπ.2 _ _ hne', ← pinnedX_neg_single, pathRoot_succ_castSucc, he]; simp⟩
  rw [← simpleRootSL2_HSL]
  have hmem : simpleRootSL2 τ K (node a) (HSL u) ∈ (simpleRootSL2 τ K (node a)).range := ⟨_, rfl⟩
  rw [range_simpleRootSL2] at hmem
  refine (Subgroup.closure_le π.range).2 ?_ hmem
  rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
  · exact hx c
  · exact hy c

/-- the `J`-torus lies in `π.range` -/
theorem closure_torus_le_range (hπ : PathHomSpec node ε₀ π) {J : Set (Fin τ.rank)}
    (hJ : J = pathSet node) :
    Subgroup.closure {x : ModGL τ K | ∃ i ∈ J, ∃ u : Kˣ, x = torusElt τ K i u} ≤ π.range := by
  rw [Subgroup.closure_le]
  rintro _ ⟨i, hi, u, rfl⟩
  rw [hJ] at hi
  obtain ⟨a, rfl⟩ := hi
  exact torusElt_mem_range hπ a u

/-- `ω = ṅ_w` inverts `π S` for the chain unipotent `S`, in characteristic 2. -/
theorem nWord_inv_chain [CharP K 2] (hπ : PathHomSpec node ε₀ π) (hp : IsPath τ m node)
    (w : List (Fin τ.rank))
    (hw : ∀ i k : Fin (m + 1), i ≠ k →
      wordImage τ w (pathRoot node i k) = pathRoot node (Fin.rev k) (Fin.rev i)) :
    nWord τ K w * (π (twProd K m (chainWord m)))⁻¹ * (nWord τ K w)⁻¹ =
      π (twProd K m (chainWord m)) := by
  have hF := flip_twProd hπ hp w hw (chainWord m)
  have hSF := chain_mul_flip (K := K) m
  have hFS : twProd K m (twFlip (chainWord m)) = (twProd K m (chainWord m))⁻¹ :=
    eq_inv_of_mul_eq_one_right hSF
  rw [hFS, map_inv] at hF
  calc nWord τ K w * (π (twProd K m (chainWord m)))⁻¹ * (nWord τ K w)⁻¹
      = (nWord τ K w * π (twProd K m (chainWord m)) * (nWord τ K w)⁻¹)⁻¹ := by group
    _ = π (twProd K m (chainWord m)) := by rw [hF, inv_inv]

end CFSG.LeanEval.Ore.ExcResidue
