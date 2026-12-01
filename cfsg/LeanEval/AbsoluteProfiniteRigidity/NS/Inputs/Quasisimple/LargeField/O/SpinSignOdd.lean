module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinStabOdd
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A1.SL2
public import CFSG.ClassicalInvolution.RouteD.TWU1Cliff
public import CFSG.LocalAnalysis.ComponentClassification.HarrisLit82T1Spin412

/-!
# Spin exactness, odd (node `om_lf_spinsign_odd`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.LieType.Universal.Spin CFSG.LieType.Steinberg.SpinFrame CFSG.LieType.Steinberg.SpinOdd
open scoped MatrixGroups
open CFSG.ComponentClassification.HarrisLit.T1

theorem spin_sign_odd' : ∃ K₀ L₀ : ℕ, ∀ (n : ℕ), 3 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → (2 : K) ≠ 0 →
    ∀ γ : Fin L₀ → MulAut (spinGroup (quadOdd n K)), ∃ a : Fin L₀ → spinGroup (quadOdd n K),
      ∀ z ∈ Subgroup.center (spinGroup (quadOdd n K)), ∃ y : Fin L₀ → spinGroup (quadOdd n K),
        z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) := by
  obtain ⟨K₁, M, hM⟩ := NikolovSegal.Quasisimple.LargeField.A1.sl2_autCover
  refine ⟨max K₁ 3, 2 * M, fun n hn K _ _ hK h2 γ => ?_⟩
  have hK1 : K₁ < Nat.card K := lt_of_le_of_lt (le_max_left _ _) hK
  have hK4 : 4 ≤ Nat.card K := by have := le_max_right K₁ 3; omega
  haveI : Finite (spinGroup (quadOdd n K)) :=
    CFSG.LieType.Steinberg.finite_spinGroup_of_ker _ (coe_ker_spinMatrix_quadOdd h2)
  choose c hc using fun i : Fin (2 * M) => spinStab_odd n hn h2 hK4 (γ i)
  have hn0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  set F := (oddFrame n K).toHypFrame with hF
  let B : Fin 2 → Subgroup (spinGroup (quadOdd n K)) := fun k =>
    (F.longSL2 hn0 true (k.val == 0)).range
  have hA : ∀ k, AutCover (B k) M := fun k =>
    AutCover.of_mulEquiv (MonoidHom.ofInjective (CFSG.LieType.Steinberg.SpinFrame.longSL2_injective F hn0 true (k.val == 0)))
      (hM K hK1)
  have hφ : ∀ (k : Fin 2) (j : Fin M) (x : spinGroup (quadOdd n K)), x ∈ B k ↔
      (fun i => γ i * MulAut.conj (c i)) (finProdFinEquiv (k, j)) x ∈ B k :=
    fun k j x => hc (finProdFinEquiv (k, j)) ⟨0, by omega⟩ ⟨1, by omega⟩ hn0 true (k.val == 0) x
  have hQ0 : quadOdd n K ≠ 0 := (nondegenerate_quadOdd n K).ne_zero
  have hZ : ∀ z ∈ Subgroup.center (spinGroup (quadOdd n K)), ∃ s : Fin 2 → spinGroup (quadOdd n K),
      (∀ k, s k ∈ B k) ∧ z = prodFin s := by
    intro z hz
    rw [center_spinGroup_quadOdd_eq_ker h2 hn, ← ker_spinMatrix] at hz
    have hz' : z ∈ ((spinMatrix (quadOdd n K)).ker : Set (spinGroup (quadOdd n K))) := hz
    rw [coe_ker_spinMatrix_quadOdd h2] at hz'
    rcases hz' with rfl | rfl
    · exact ⟨fun _ => 1, fun k => one_mem _, by simp [prodFin]⟩
    · refine ⟨![F.longSL2 hn0 true true (-1), F.longSL2 hn0 true false (-1)], fun k => ?_, ?_⟩
      · fin_cases k
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      · have := CFSG.ClassicalInvolution.RouteD.TWU.longSL2_neg_one_mul_twin hQ0 F hn0 true true
        simpa [prodFin, List.ofFn_succ] using this.symm
  obtain ⟨a', ha'⟩ := blocks_cover B hA (fun i => γ i * MulAut.conj (c i)) hφ
    (Subgroup.center (spinGroup (quadOdd n K)) : Set _) hZ
  refine ⟨fun i => c i * a' i, fun z hz => ?_⟩
  obtain ⟨y, hy⟩ := ha' z hz
  refine ⟨y, hy.trans ?_⟩
  congr 1
  funext i
  simp [map_mul, mul_assoc]

end NikolovSegal.Quasisimple.LargeField.O
