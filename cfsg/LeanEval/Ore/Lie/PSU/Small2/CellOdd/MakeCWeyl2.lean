module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.PrepOdd
public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.Help

/-!
# `exists_conj_C_ne` via the Weyl swap: assembly
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {m : ℕ}

theorem isUnit_A11 (hσ : ∀ x, σ (σ x) = x) (A11 D : Matrix (Fin m) (Fin m) K) (hD : IsUnit D)
    (h : adjM σ A11 * Jm K m * D = Jm K m) : IsUnit A11 := by
  have hJ0 : (Jm K m).det ≠ 0 := by
    have := congrArg Matrix.det (Jm_mul_Jm (K := K) m)
    rw [det_mul, det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  have h1 := congrArg Matrix.det h
  rw [det_mul, det_mul, det_adjM] at h1
  rw [Matrix.isUnit_iff_isUnit_det] at hD ⊢
  have hσd : σ A11.det ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul] at h1
    exact hJ0 h1.symm
  exact isUnit_iff_ne_zero.2 (fun h0 => hσd (by rw [h0, map_zero]))

/-- conjugation by `radUO` keeps the block-upper-triangular shape and the corner -/
theorem conj_radUO_shape {c g : GL (Fin (m + 1 + m)) K} (hc : c ∈ radUO σ m)
    {Aa : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K} {Bb : Matrix (Fin m ⊕ Fin 1) (Fin m) K}
    {D : Matrix (Fin m) (Fin m) K}
    (hg : rrO K m g.val = fromBlocks Aa Bb 0 D) :
    ∃ Aa' Bb', rrO K m ((c * g * c⁻¹ : GL (Fin (m + 1 + m)) K) :
      Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = fromBlocks Aa' Bb' 0 D := by
  have hci : c⁻¹ ∈ radUO σ m := (radUO σ m).inv_mem hc
  obtain ⟨-, u, X, hcX⟩ := hc
  obtain ⟨-, u', X', hcX'⟩ := hci
  have := fB_upper_conj (fromBlocks 1 u 0 1) Aa (fromBlocks 1 u' 0 1) X X' Bb D
  refine ⟨(fromBlocks 1 u 0 1 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) * Aa * fromBlocks 1 u' 0 1,
    (fromBlocks 1 u 0 1 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) * Aa * X' +
      ((fromBlocks 1 u 0 1 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) * Bb + X * D), ?_⟩
  rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hcX, hcX', hg]
  exact this

/-- **`exists_conj_C_ne` via the Weyl swap.** -/
theorem exists_conj_C_ne_weyl (hσ : ∀ x, σ (σ x) = x) (hne : ∃ x, σ x ≠ x) (hm : 2 ≤ m)
    (g : GL (Fin (m + 1 + m)) K) (hg : g ∈ SUn σ (m + 1 + m))
    (hnc : ∀ a : K, (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) ≠ a • 1)
    (hD : IsUnit (toBlocks₂₂ (rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K))))
    (hC0 : toBlocks₂₁ (rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) = 0) :
    ∃ c ∈ SUn σ (m + 1 + m),
      IsUnit (toBlocks₂₂ (rrO K m ((c * g * c⁻¹ : GL (Fin (m + 1 + m)) K) :
        Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K))) ∧
      toBlocks₂₁ (rrO K m ((c * g * c⁻¹ : GL (Fin (m + 1 + m)) K) :
        Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) ≠ 0 := by
  obtain ⟨s, ε, hsS, hεε, hs, hsi⟩ := exists_weyl (m := m) hσ
  have hε0 : ε ≠ 0 := left_ne_zero_of_mul_eq_one hεε
  obtain ⟨c0, hc0, hC0', hnz⟩ := prep_exists hσ hne hm g hg hnc hD hC0 ε ε hε0
  have hg'S : c0 * g * c0⁻¹ ∈ SUn σ (m + 1 + m) :=
    (SUn σ _).mul_mem ((SUn σ _).mul_mem (radUO_le_SUn hc0) hg) ((SUn σ _).inv_mem (radUO_le_SUn hc0))
  obtain ⟨Aa, Bb, D, hgb⟩ : ∃ Aa Bb D, rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) =
      fromBlocks Aa Bb 0 D := ⟨_, _, _, by rw [← hC0, fromBlocks_toBlocks]⟩
  have hDD : D = toBlocks₂₂ (rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) := by
    rw [hgb, toBlocks_fromBlocks₂₂]
  obtain ⟨Aa', Bb', hg'rr⟩ := conj_radUO_shape hc0 hgb
  have hh' := (memO_Un_iff _).1 hg'S.1
  rw [hg'rr] at hh'
  obtain ⟨A11, a12, d, B1, B2, hA', hB', hdd, R1, R2⟩ := g_struct hσ Aa' Bb' D hh'
  refine ⟨s * c0, (SUn σ _).mul_mem hsS (radUO_le_SUn hc0), ?_, ?_⟩
  · have e : rrO K m ((s * c0 * g * (s * c0)⁻¹ : GL (Fin (m + 1 + m)) K) :
        Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) =
        sB m ε * fromBlocks (fromBlocks A11 a12 0 (sc d)) (fromRows B1 B2) 0 D * sB m ε := by
      have : s * c0 * g * (s * c0)⁻¹ = s * (c0 * g * c0⁻¹) * s⁻¹ := by group
      rw [this, Units.val_mul, Units.val_mul, map_mul, map_mul, hs, hsi, hg'rr, hA', hB']
    rw [e, (weyl_conj_blocks ε ε A11 a12 0 (sc d) B1 B2 D).1]
    have hJu : IsUnit (Jm K m) := ⟨⟨Jm K m, Jm K m, Jm_mul_Jm m, Jm_mul_Jm m⟩, rfl⟩
    exact (hJu.mul (isUnit_A11 hσ A11 D (hDD ▸ hD) R1)).mul hJu
  · have e : rrO K m ((s * c0 * g * (s * c0)⁻¹ : GL (Fin (m + 1 + m)) K) :
        Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) =
        sB m ε * rrO K m ((c0 * g * c0⁻¹ : GL (Fin (m + 1 + m)) K) :
          Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) * sB m ε := by
      have : s * c0 * g * (s * c0)⁻¹ = s * (c0 * g * c0⁻¹) * s⁻¹ := by group
      rw [this, Units.val_mul, Units.val_mul, map_mul, map_mul, hs, hsi]
    rw [e]; exact hnz

end CFSG.LeanEval.Ore.SUn.Cell
