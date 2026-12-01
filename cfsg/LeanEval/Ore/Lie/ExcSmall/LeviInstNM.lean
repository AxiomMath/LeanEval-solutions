module

public import LeanEval.Ore.Lie.ExcSmall.LeviInst
public import LeanEval.Ore.Lie.ExcSmall.RoutePNMData
public import LeanEval.Ore.Lie.ExcSmall.RoutePNMTorus

/-! Levi factorisation for the non-maximal route-P Levis `nmJ τ` (E6: `A₄`, E7: `A₅`). -/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley Matrix
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley CFSG.LocalAnalysis.ComponentInitial

variable {K : Type} [Field K]

/-- E6 with `α5, α6` removed: path `α1 – α3 – α4 – α2`. -/
@[expose] def nodeNME6 : Fin 4 → Fin Tag.E6.rank := fun a =>
  ⟨(![0, 2, 3, 1] : Fin 4 → ℕ) a, by revert a; decide⟩
/-- E7 with `α2, α7` removed: path `α1 – α3 – α4 – α5 – α6`. -/
@[expose] def nodeNME7 : Fin 5 → Fin Tag.E7.rank := fun a =>
  ⟨(![0, 2, 3, 4, 5] : Fin 5 → ℕ) a, by revert a; decide⟩

theorem isPath_NME6 : IsPath Tag.E6 4 nodeNME6 := ⟨by decide, by decide, by decide⟩
theorem isPath_NME7 : IsPath Tag.E7 5 nodeNME7 := ⟨by decide, by decide, by decide⟩

theorem pathRootsOK_NME6 : PathRootsOK Tag.E6 nodeNME6 := by
  apply pathRootsOK_of_check
  decide +kernel

theorem pathRootsOK_NME7 : PathRootsOK Tag.E7 nodeNME7 := by
  apply pathRootsOK_of_check
  decide +kernel

theorem nmJ_eq_pathSet {τ : Tag} {m : ℕ} {node : Fin m → Fin τ.rank}
    (h : ∀ i : Fin τ.rank, (nmRem τ i = false ↔ ∃ a, node a = i)) : nmJ τ = pathSet node := by
  ext i
  exact h i

theorem hdiag_nm (τ : Tag) (h : τ = .E6 ∨ τ = .E7) :
    ∀ k ∈ nmJ τ, ∀ d : Kˣ, ∃ b : Fin τ.rank → Kˣ, rootDiagUnit τ b ∈ torusGroup τ K ∧
      ∀ i ∈ nmJ τ, b i = if i = k then d else 1 :=
  fun k hk d => diag_of_act k d (routeNM_torus_surj_aux τ h k hk d)

section Final

variable [Finite K]

theorem levi_NME6 (hK : 4 ≤ Nat.card K) {v u : ModGL Tag.E6 K}
    (hv : v ∈ negLeviUnipotent Tag.E6 K (nmJ Tag.E6))
    (hu : u ∈ parabolicLeviUnipotent Tag.E6 K (nmJ Tag.E6)) :
    ∃ b₁ n : ModGL Tag.E6 K, b₁ ∈ parabolicLevi Tag.E6 K (nmJ Tag.E6) ∧
      n ∈ parabolicLevi Tag.E6 K (nmJ Tag.E6) ∧
      (∃ N : ℕ, ((b₁ : Module.End K (RootModule Tag.E6 K)) - 1) ^ N = 0) ∧
      v * u = b₁ * (n * b₁⁻¹ * n⁻¹) := by
  have hJ : nmJ Tag.E6 = pathSet nodeNME6 := nmJ_eq_pathSet (by decide)
  have hinj : Function.Injective nodeNME6 := by decide
  have hT := fun d => hT_single (K := K) (hdiag_nm Tag.E6 (Or.inl rfl)) hJ hinj (by decide : 0 < 4) d
  obtain ⟨ε, π, hspec2⟩ := path_hom_ct (K := K) isPath_NME6 pathRootsOK_NME6 (Or.inr rfl)
  rw [hJ] at hv hu ⊢
  exact levi_unip_factor_path hK (by decide : 0 < 4) pathRootsOK_NME6 isPath_NME6 hspec2 hT hv hu

theorem levi_NME7 (hK : 4 ≤ Nat.card K) {v u : ModGL Tag.E7 K}
    (hv : v ∈ negLeviUnipotent Tag.E7 K (nmJ Tag.E7))
    (hu : u ∈ parabolicLeviUnipotent Tag.E7 K (nmJ Tag.E7)) :
    ∃ b₁ n : ModGL Tag.E7 K, b₁ ∈ parabolicLevi Tag.E7 K (nmJ Tag.E7) ∧
      n ∈ parabolicLevi Tag.E7 K (nmJ Tag.E7) ∧
      (∃ N : ℕ, ((b₁ : Module.End K (RootModule Tag.E7 K)) - 1) ^ N = 0) ∧
      v * u = b₁ * (n * b₁⁻¹ * n⁻¹) := by
  have hJ : nmJ Tag.E7 = pathSet nodeNME7 := nmJ_eq_pathSet (by decide)
  have hinj : Function.Injective nodeNME7 := by decide
  have hT := fun d => hT_single (K := K) (hdiag_nm Tag.E7 (Or.inr rfl)) hJ hinj (by decide : 0 < 5) d
  obtain ⟨ε, π, hspec2⟩ := path_hom_ct (K := K) isPath_NME7 pathRootsOK_NME7 (Or.inr rfl)
  rw [hJ] at hv hu ⊢
  exact levi_unip_factor_path hK (by decide : 0 < 5) pathRootsOK_NME7 isPath_NME7 hspec2 hT hv hu

theorem levi_nm (τ : Tag) (h : τ = .E6 ∨ τ = .E7) (hK : 4 ≤ Nat.card K) {v u : ModGL τ K}
    (hv : v ∈ negLeviUnipotent τ K (nmJ τ)) (hu : u ∈ parabolicLeviUnipotent τ K (nmJ τ)) :
    ∃ b₁ n : ModGL τ K, b₁ ∈ parabolicLevi τ K (nmJ τ) ∧ n ∈ parabolicLevi τ K (nmJ τ) ∧
      (∃ N : ℕ, ((b₁ : Module.End K (RootModule τ K)) - 1) ^ N = 0) ∧
      v * u = b₁ * (n * b₁⁻¹ * n⁻¹) := by
  rcases h with rfl | rfl
  · exact levi_NME6 hK hv hu
  · exact levi_NME7 hK hv hu

end Final

end CFSG.LeanEval.Ore.ExcSmall
