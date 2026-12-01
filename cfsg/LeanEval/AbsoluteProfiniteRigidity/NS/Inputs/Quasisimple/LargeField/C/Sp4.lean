module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.Sp4Levi
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.Std
public import CFSG.ClassicalInvolution.ModelFacts.Orth15OuterSp4

/-!
# `Sp_4(K)`, `K` large of odd characteristic: `sp4_autCover`, `psp4_autCover`

Same 9-block route as `sp_core`, with the Levi `SL_2` covered by four `sur_a` blocks
(`sp4_cover_levi`) instead of `A.sl_core`.  The automorphisms of `PSp_4(K)`, `K` odd, are
`conjAut A * fieldAut σ` (`exists_conjAut_fieldAut_sp4`).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.C

open Matrix CFSG.Open NikolovSegal.Quasisimple.Width.Sp
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag
open NikolovSegal.Quasisimple.LargeField.A (CoverSet)

theorem sp4_core : ∃ K₀ M : ℕ, ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (μ : Fin M → Kˣ) (σ : Fin M → (K ≃+* K)), ∃ c : Fin M → StatedSp 2 K,
      ∀ g : StatedSp 2 K, ∃ x : Fin M → StatedSp 2 K,
        g = prodFin fun i => twComm (MulAut.conj (c i) * spStd 2 K (μ i) (σ i)) (x i) := by
  obtain ⟨K₁, Lp, hP⟩ := sp_coverP
  obtain ⟨K₂, Lm, hPm⟩ := sp_coverPm
  refine ⟨max K₁ (max K₂ 2), 9 * (4 * 4 + Lp + Lm), fun K _ _ hK μ σ => ?_⟩
  have hK1 : K₁ < Nat.card K := lt_of_le_of_lt (le_max_left _ _) hK
  have hK2 : K₂ < Nat.card K := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hK3 : 2 < Nat.card K := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hK
  exact sp_core_aux (by omega)
    ((sp4_cover_levi hK3).mono (by omega))
    ((show SpCov 2 K (Pset 2 K) Lp from fun μ σ => hP 2 K hK1 μ σ).mono (by omega))
    ((show SpCov 2 K (Pmset 2 K) Lm from fun μ σ => hPm 2 K hK2 μ σ).mono (by omega)) μ σ

theorem sp4_autCover : ∃ K₀ M : ℕ, ∀ (K : Type) [Field K] [Finite K], (2 : K) ≠ 0 →
    K₀ < Nat.card K → AutCover (StatedSp 2 K) M := by
  obtain ⟨K₀, M, h⟩ := sp4_core
  refine ⟨max K₀ 4, M, fun K _ _ h2 hK => ?_⟩
  have hK0 : K₀ < Nat.card K := lt_of_le_of_lt (le_max_left _ _) hK
  have hK4 : 4 ≤ Nat.card K := (le_max_right _ _).trans hK.le
  have hform := fun β => CFSG.ClassicalInvolution.ModelFacts.Orth15.OuterSp4.exists_conjAut_fieldAut_sp4 h2 β
  refine autCover_of_standard {γ : MulAut (StatedSp 2 K) | ∃ (μ : Kˣ) (σ : K ≃+* K), γ = spStd 2 K μ σ}
    (fun β => ?_) M (fun γ hγ => ?_)
  · obtain ⟨g, μ, σ, e⟩ := sp_std_form_of hK4 hform β
    exact ⟨g, _, ⟨μ, σ, rfl⟩, e⟩
  · choose μ σ he using hγ
    obtain ⟨c, hc⟩ := h K hK0 μ σ
    refine ⟨c, fun g => ?_⟩
    obtain ⟨x, hx⟩ := hc g
    refine ⟨x, ?_⟩
    rw [hx]
    simp only [he]

theorem psp4_autCover : ∃ K₀ M : ℕ, ∀ (K : Type) [Field K] [Finite K], (2 : K) ≠ 0 →
    K₀ < Nat.card K → AutCover (StatedProj (StatedSp 2 K)) M := by
  obtain ⟨K₀, M, h⟩ := sp4_core
  refine ⟨K₀, M, fun K _ _ h2 hK => ?_⟩
  have hform := fun β => CFSG.ClassicalInvolution.ModelFacts.Orth15.OuterSp4.exists_conjAut_fieldAut_sp4 h2 β
  refine autCover_of_standard {γ : MulAut (StatedProj (StatedSp 2 K)) |
      ∃ (μ : Kˣ) (σ : K ≃+* K), γ = conjAut 2 K (dMu 2 K μ) * fieldAut 2 K σ}
    (fun β => ?_) M (fun γ hγ => ?_)
  · obtain ⟨g, μ, σ, e⟩ := sp_psp_std_form_of hform β
    exact ⟨g, _, ⟨μ, σ, rfl⟩, e⟩
  · choose μ σ he using hγ
    obtain ⟨c, hc⟩ := h K hK μ σ
    refine ⟨fun i => proj 2 K (c i), fun g => ?_⟩
    obtain ⟨g, rfl⟩ := proj_surjective g
    obtain ⟨x, hx⟩ := hc g
    refine ⟨fun i => proj 2 K (x i), ?_⟩
    rw [hx]
    simp only [prodFin, map_list_prod, List.map_ofFn]
    congr 1
    congr 1
    funext i
    have hi : MulAut.conj (proj 2 K (c i)) * γ i =
        spDescent 2 K (MulAut.conj (c i) * spStd 2 K (μ i) (σ i)) := by
      rw [map_mul, spDescent_conj, spDescent_spStd, he i]
    have key : ∀ (β : MulAut (StatedSp 2 K)) (y : StatedSp 2 K),
        twComm (spDescent 2 K β) (proj 2 K y) = proj 2 K (twComm β y) := fun β y => by
      simp only [twComm, map_mul, map_inv, spDescent_proj]
    simp only [Function.comp]
    rw [hi, key]

end NikolovSegal.Quasisimple.LargeField.C
