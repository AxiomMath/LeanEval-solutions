module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Pivot
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.SpecInv

/-!
# Levi induction for Ω⁻: every element of `Ω_m` is a commutator in `Ω_m`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K]

/-- Every element of `Ω_m` is a commutator of two elements of `Ω_m`. -/
@[expose] def Full (m : ℕ) (K : Type) [Field K] (b c : K) : Prop :=
  ∀ g ∈ OmegaM m K b c, IsCommIn (OmegaM m K b c) g

theorem isComm_conj_iso {m : ℕ} (b c : K) {k g : GL (Idx m) K} (hk : k ∈ Iso m K b c)
    (h : IsCommIn (OmegaM m K b c) (k * g * k⁻¹)) : IsCommIn (OmegaM m K b c) g := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  have hk' : k⁻¹ ∈ Iso m K b c := (Iso m K b c).inv_mem hk
  refine ⟨k⁻¹ * x * k⁻¹⁻¹, ?_, k⁻¹ * y * k⁻¹⁻¹, ?_, ?_⟩
  · exact conj_mem_omega m K b c hk' hx
  · exact conj_mem_omega m K b c hk' hy
  · have : k⁻¹ * (x * y * x⁻¹ * y⁻¹) * k⁻¹⁻¹ = g := by rw [hxy]; group
    rw [← this]; group

theorem exists_ne_one_unit [Finite K] (hK : 3 ≤ Nat.card K) : ∃ β : Kˣ, β ≠ 1 := by
  classical
  haveI := Fintype.ofFinite K
  have h : 1 < Nat.card Kˣ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card]; omega
  haveI := Finite.one_lt_card_iff_nontrivial.1 h
  exact exists_ne 1

/-- The inductive step. -/
theorem full_succ [Finite K] {m : ℕ} (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (hq : 4 * m + 6 ≤ Nat.card K) (hm : 1 ≤ m)
    (hS : ∀ M : GL (Idx m) K, M ∈ Iso m K b c → embGL0 m K M ∈ OmegaM (m + 1) K b c →
      M ∈ OmegaM m K b c)
    (hNeg : ∀ g : GL (Idx (m + 1)) K, g ∈ OmegaM (m + 1) K b c →
      g ∈ CFSG.Open.StatedScalars (Idx (m + 1)) K → IsCommIn (OmegaM (m + 1) K b c) g)
    (IH : Full m K b c) : Full (m + 1) K b c := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  intro g hg
  by_cases hgs : g ∈ CFSG.Open.StatedScalars (Idx ((m' + 1) + 1)) K
  · exact hNeg g hg hgs
  have hK3 : 3 ≤ Nat.card K := by omega
  obtain ⟨β, hβ⟩ := exists_ne_one_unit hK3
  have hgI : g ∈ IsoG (Q ((m' + 1) + 1) K b c) := isoG_of_iso' b c (omega_le_iso _ b c hg)
  obtain ⟨k, hk, hpiv⟩ := pivot_exists b c hbc hK3 hm g hgI hgs
  have hkI : k ∈ Iso ((m' + 1) + 1) K b c := iso_of_isoG' b c hk
  have hg' : k * g * k⁻¹ ∈ OmegaM ((m' + 1) + 1) K b c := conj_mem_omega _ K b c hkI hg
  have hg'I : k * g * k⁻¹ ∈ IsoG (Q ((m' + 1) + 1) K b c) := isoG_of_iso' b c (omega_le_iso _ b c hg')
  obtain ⟨w₁, w₂, h₁, h₂, G, hG, hdec⟩ := levi_step b c hg'I hpiv
  have hGI : G ∈ Iso (m' + 1) K b c := iso_of_isoG' b c hG
  have hlow : zlow b c w₁ h₁ ∈ OmegaM ((m' + 1) + 1) K b c := zlow_mem_omega b c β hβ h₁
  have hup : zup b c w₂ h₂ ∈ OmegaM ((m' + 1) + 1) K b c := zup_mem_omega b c β hβ h₂
  have hemb : embGL0 (m' + 1) K G ∈ OmegaM ((m' + 1) + 1) K b c := by
    have e : embGL0 (m' + 1) K G = (zlow b c w₁ h₁)⁻¹ * (k * g * k⁻¹) * (zup b c w₂ h₂)⁻¹ := by
      rw [hdec]; group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hlow) hg')
      (Subgroup.inv_mem _ hup)
  have hGΩ : G ∈ OmegaM (m' + 1) K b c := hS G hGI hemb
  obtain ⟨a, ha, k', hk', hab⟩ := IH G hGΩ
  obtain ⟨μ, n1, n2⟩ := exists_mu_iso b c hbc
    (isoG_of_iso' b c (omega_le_iso _ b c ha)) hq
  have := step_comm b c β hβ a k' ha hk' μ n1 n2 h₁ h₂
  rw [hab, ← hdec] at this
  exact isComm_conj_iso b c hkI this

end CFSG.LeanEval.Ore.OmegaMinus
