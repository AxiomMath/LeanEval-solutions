module

public import LeanEval.Ore.Lie.ExcSmall.LeviCT4
public import LeanEval.Ore.Lie.ExcSmall.LeviA2Hom

/-!
# `path_hom`: the hom `SL_{m+1}(K) → ModGL τ K` along a type-A path, via Curtis–Tits
-/

public section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley RootOps
open scoped MatrixGroups

variable {τ : Tag} {K : Type} [Field K] {m : ℕ} {node : Fin m → Fin τ.rank}

/-- **Path homomorphism.**  For a type-A path of simple roots in `τ` (with all root commutator
constants `±1` when `m ≥ 3`), `SL_{m+1}(K)` maps onto the path subgroup, sending transvections to
path-root elements. -/
theorem path_hom_ct [Finite K] (hp : IsPath τ m node) (hR : PathRootsOK τ node)
    (hCB : m ≤ 2 ∨ commConstBound τ = 1) :
    ∃ (ε : Fin (m + 1) → Fin (m + 1) → ℤ) (π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →*
        ModGL τ K), PathHomSpec node ε π := by
  classical
  have hθ : ∀ (i : Fin m) (h : i.val + 1 < m), ∃ θ : SL(3, K) →* ModGL τ K,
      (∀ c, θ (Matrix.SpecialLinearGroup.transvection (show (0 : Fin 3) ≠ 1 by decide) c) =
        xUnit τ K (node i) c) ∧
      (∀ c, θ (Matrix.SpecialLinearGroup.transvection (show (1 : Fin 3) ≠ 0 by decide) c) =
        yUnit τ K (node i) c) ∧
      (∀ c, θ (Matrix.SpecialLinearGroup.transvection (show (1 : Fin 3) ≠ 2 by decide) c) =
        xUnit τ K (node ⟨i.val + 1, h⟩) c) ∧
      (∀ c, θ (Matrix.SpecialLinearGroup.transvection (show (2 : Fin 3) ≠ 1 by decide) c) =
        yUnit τ K (node ⟨i.val + 1, h⟩) c) := fun i h => by
    have hadj := hp.adj i ⟨i.val + 1, h⟩ rfl
    exact a2_adjacent_hom τ K (node i) (node ⟨i.val + 1, h⟩) hadj.1 hadj.2
  obtain ⟨F, hF⟩ := ctFamily_of_a2 hp hθ
  obtain ⟨ψ, hψ⟩ := ct_hom F
  have hψ' : ∀ (i : Fin m) (A : SL(2, K)),
      ψ (CFSG.ClassicalInvolution.WeakCT.blockSL2 K m i A) = simpleRootSL2 τ K (node i) A := by
    intro i A
    rw [hψ, hF]
  have hgood := good_all hp hR hCB (fun {i j k} hij hjk => hC_neg hp hR hCB hij hjk) hψ'
  refine ⟨fun i k => if h : i = k then 1 else (hgood i k h).choose, ψ, fun i k => ?_, ?_⟩
  · by_cases h : i = k
    · simp [h]
    · simp only [dif_neg h]; exact (hgood i k h).choose_spec.1
  · intro i k hik c
    simp only [dif_neg hik]
    exact (hgood i k hik).choose_spec.2 c

end CFSG.LeanEval.Ore.ExcSmall
