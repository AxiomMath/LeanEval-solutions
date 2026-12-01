module

public import LeanEval.Ore.Lie.ExcSmall.LeviCT5
public import LeanEval.Ore.Lie.ExcSmall.LeviCT4
public import CFSG.ClassicalInvolution.WeakCT.Amalgam

/-!
# Path homomorphism with normalised simple letters (exceptional residue, odd characteristic)

`path_hom_ct_norm`: the same as `path_hom_ct`, together with
`π (t_{i,i+1}(c)) = xUnit (node i) c` and `π (t_{i+1,i}(c)) = yUnit (node i) c`.
-/

public section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley RootOps
open scoped MatrixGroups

variable {τ : Tag} {K : Type} [Field K] {m : ℕ} {node : Fin m → Fin τ.rank}

theorem uSL_eq_transvection (c : K) :
    uSL c = Matrix.SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) c := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uSL, Matrix.SpecialLinearGroup.transvection_coe, Matrix.transvection, Matrix.single_apply]

theorem vSL_eq_transvection (c : K) :
    vSL c = Matrix.SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) c := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vSL, Matrix.SpecialLinearGroup.transvection_coe, Matrix.transvection, Matrix.single_apply]

theorem path_hom_ct_norm [Finite K] (hp : IsPath τ m node) (hR : PathRootsOK τ node)
    (hCB : m ≤ 2 ∨ commConstBound τ = 1) :
    ∃ (ε : Fin (m + 1) → Fin (m + 1) → ℤ) (π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →*
        ModGL τ K), PathHomSpec node ε π ∧
      (∀ (i : Fin m) (c : K), π (Matrix.SpecialLinearGroup.transvection
        (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) c) = xUnit τ K (node i) c) ∧
      (∀ (i : Fin m) (c : K), π (Matrix.SpecialLinearGroup.transvection
        (show i.succ ≠ i.castSucc from Fin.castSucc_lt_succ.ne') c) = yUnit τ K (node i) c) := by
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
  refine ⟨fun i k => if h : i = k then 1 else (hgood i k h).choose, ψ, ⟨fun i k => ?_, ?_⟩, ?_, ?_⟩
  · by_cases h : i = k
    · simp [h]
    · simp only [dif_neg h]; exact (hgood i k h).choose_spec.1
  · intro i k hik c
    simp only [dif_neg hik]
    exact (hgood i k hik).choose_spec.2 c
  · intro i c
    rw [← CFSG.ClassicalInvolution.WeakCT.blockSL2_transvection_up i c, hψ', ← uSL_eq_transvection,
      simpleRootSL2_uSL]
  · intro i c
    rw [← CFSG.ClassicalInvolution.WeakCT.blockSL2_transvection_down i c, hψ', ← vSL_eq_transvection,
      simpleRootSL2_vSL]

end CFSG.LeanEval.Ore.ExcSmall
