module

public import LeanEval.Ore.Lie.ExcResidue.BitF4Red
public import LeanEval.Ore.Lie.ExcResidue.BitF4Layer

/-!
# `ClaimC` from the three-layer table

`claimC_of_tab`: if the finite check `TabStmt` holds for the three layer lists at every level
`2 ≤ m ≤ H`, and `Sp (H+1)` is trivial, then `ClaimC` holds.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LieType.Chevalley.EvenOddRadical CFSG.LeanEval.Ore.Chev CFSG.LeanEval.Ore.ExcSmall

variable {τ : Tag} {K : Type} [Field K]

/-- The finite table statement for level `m` and layer lists `L0 L1 L2`. -/
@[expose] def TabStmt (τ : Tag) (K : Type) [Field K] (m : ℕ) (L0 L1 L2 : List (Fin τ.rank → ℤ)) :
    Prop :=
  ∀ c0 c1 c2 : (Fin τ.rank → ℤ) → K, (∃ α ∈ L0, c0 α ≠ 0) →
    ∃ (i : Fin τ.rank) (w : K), ∃ a b : Label τ, a ≠ b ∧ wl τ 1 a < wl τ 1 b + m ∧
      ent (yUnit τ K i w * (prodE τ K L0 c0 * prodE τ K L1 c1 * prodE τ K L2 c2) *
        (yUnit τ K i w)⁻¹) a b ≠ 0

theorem claimC_of_tab (hB : ConjBound τ) (H : ℕ)
    (hSp : ∀ m, H < m → ∀ U ∈ Sp τ K 1 m, U = 1)
    (hTab : ∀ m : ℕ, 2 ≤ m → m ≤ H → ∃ L0 L1 L2 : List (Fin τ.rank → ℤ),
      L0.Nodup ∧ L1.Nodup ∧ L2.Nodup ∧
      (∀ α, α ∈ L0 ↔ IsRoot τ α ∧ height α = m) ∧
      (∀ α, α ∈ L1 ↔ IsRoot τ α ∧ height α = (m + 1 : ℕ)) ∧
      (∀ α, α ∈ L2 ↔ IsRoot τ α ∧ height α = (m + 2 : ℕ)) ∧ TabStmt τ K m L0 L1 L2) :
    ClaimC τ K := by
  intro m hm U hU hw
  obtain ⟨a0, b0, hab0, hne0⟩ := hw
  by_cases hmH : H < m
  · exfalso
    have := hSp m hmH U hU
    subst this
    exact hne0 (ent_one_of_ne (ne_of_wl (by omega) hab0))
  · push Not at hmH
    obtain ⟨L0, L1, L2, hn0, hn1, hn2, hL0, hL1, hL2, hT⟩ := hTab m hm hmH
    obtain ⟨c0, c1, c2, V, hV, hUeq⟩ := sp_layers3 (by omega) hn0 hn1 hn2 hL0 hL1 hL2 hU
    have hcoord : ∃ α ∈ L0, c0 α ≠ 0 := by
      refine layers3_coord (c1 := c1) (c2 := c2) (by omega) hn0 hL0 hL1 hL2 hV hab0 ?_
      rw [← hUeq]; exact hne0
    obtain ⟨i, w, a, b, hab, hlt, hne⟩ := hT c0 c1 c2 hcoord
    set Y := yUnit τ K i w with hY
    set P := prodE τ K L0 c0 * prodE τ K L1 c1 * prodE τ K L2 c2 with hP
    have hPSp : P ∈ Sp τ K 1 m := by
      have h0 : prodE τ K L0 c0 ∈ Sp τ K 1 m := prodE_mem_Sp m L0 (layer_hl hL0) c0
      have h1 : prodE τ K L1 c1 ∈ Sp τ K 1 m :=
        Sp_mono (Nat.le_succ m) (prodE_mem_Sp (m + 1) L1 (layer_hl hL1) c1)
      have h2 : prodE τ K L2 c2 ∈ Sp τ K 1 m :=
        Sp_mono (by omega) (prodE_mem_Sp (m + 2) L2 (layer_hl hL2) c2)
      exact mul_mem (mul_mem h0 h1) h2
    have hX : Y * P * Y⁻¹ ∈ Sp τ K 1 1 := Sp_mono (by omega) (conj_Sp_le hB i w hm P hPSp)
    have hW : Y * V * Y⁻¹ ∈ Sp τ K 1 (m + 1) := by
      have := conj_Sp_le hB i w (n := m + 3) (by omega) V hV
      have e : max (m + 3 - 2) 1 = m + 1 := by omega
      rwa [e] at this
    obtain ⟨m', hm'1, hm'm, hXm', a', b', hab', hne'⟩ :=
      exists_level_of_Sp1 hX ⟨a, b, hab, hlt, hne⟩
    have hWl : Y * V * Y⁻¹ ∈ lev τ K 1 m' := lev_mono (by omega) (Sp_le_lev (m + 1) hW)
    have hXl : Y * P * Y⁻¹ ∈ lev τ K 1 m' := Sp_le_lev m' hXm'
    have hWz : ent (Y * V * Y⁻¹) a' b' = 0 :=
      lev_ent_zero (Sp_le_lev (m + 1) hW)
        (by rw [hab']; have h5 : m' < m + 1 := by omega
            have : (m' : ℝ) < m + 1 := by exact_mod_cast h5
            push_cast; linarith)
        (ne_of_wl hm'1 hab')
    refine ⟨i, w, a', b', ne_of_wl hm'1 hab', ?_, ?_⟩
    · rw [hab']
      have : (m' : ℝ) < m := by exact_mod_cast hm'm
      linarith
    · have e : Y * U * Y⁻¹ = (Y * P * Y⁻¹) * (Y * V * Y⁻¹) := by
        rw [hUeq]; simp only [hP]; group
      rw [e, ent_mul hm'1 hXl hWl hab', hWz, add_zero]
      exact hne'

end CFSG.LeanEval.Ore.ExcResidue
