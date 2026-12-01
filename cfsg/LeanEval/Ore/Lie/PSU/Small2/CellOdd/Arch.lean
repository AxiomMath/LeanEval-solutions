module

public import LeanEval.Ore.Lie.PSU.Small2.Defs
public import LeanEval.Ore.Lie.PSU.Small.OddAssembly
public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.Glue
public import LeanEval.Ore.Lie.GLCore.Split

/-!
# `cell_adjust_odd`: architecture

`cell_odd` + `ldu_odd` give `c g c⁻¹ = x · lev(l, d) · z`; the heart (`odd_adjust`) adjusts this by
further conjugation so that `d = 1`, `l` nonscalar and (`q = 2`, `m ≤ 3`) not a transvection.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {m : ℕ}

/-- **C1, odd** (proved from `odd_adjust`). -/
theorem cell_adjust_odd_pf {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) (hm : 2 ≤ m) (g : GL (Fin (m + 1 + m)) K)
    (hg : g ∈ SUn σ (m + 1 + m))
    (hnc : ∀ a : K, (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) ≠ a • 1) :
    (∃ c ∈ SUn σ (m + 1 + m), ∃ x ∈ radUO σ m, ∃ z ∈ radVO σ m, ∃ l : GL (Fin m) K,
      (l : Matrix (Fin m) (Fin m) K).det = σ (l : Matrix (Fin m) (Fin m) K).det ∧
      (∀ a : K, (l : Matrix (Fin m) (Fin m) K) ≠ a • 1) ∧
      c * g * c⁻¹ = x * levEltO σ m l 1 * z) ∨
    (q = 2 ∧ ((g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) - 1).rank = 1) := by
  have hne := exists_ne_of_frobenius' hσq hK hq
  obtain ⟨z0, hz0, hD⟩ := cell_odd hσ hne g hg.1
  set g1 : GL (Fin (m + 1 + m)) K := z0 * g * z0⁻¹ with hg1
  have hg1S : g1 ∈ SUn σ (m + 1 + m) :=
    (SUn σ _).mul_mem ((SUn σ _).mul_mem hz0 hg) ((SUn σ _).inv_mem hz0)
  obtain ⟨x, hx, z, hz, l, d, hd, hgeq, hdet⟩ := ldu_odd hσ g1 hg1S hD
  have hmat : (g1 : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) =
      (z0 : Matrix _ _ K) * (g : Matrix _ _ K) * ((z0⁻¹ : GL (Fin (m + 1 + m)) K) : Matrix _ _ K) := by
    rw [hg1, Units.val_mul, Units.val_mul]
  have h1 : (z0 : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) *
      ((z0⁻¹ : GL (Fin (m + 1 + m)) K) : Matrix _ _ K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : ((z0⁻¹ : GL (Fin (m + 1 + m)) K) : Matrix _ _ K) *
      (z0 : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hg_eq : (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) =
      ((z0⁻¹ : GL (Fin (m + 1 + m)) K) : Matrix _ _ K) * (g1 : Matrix _ _ K) *
        (z0 : Matrix _ _ K) := by
    have : g = z0⁻¹ * g1 * z0 := by rw [hg1]; group
    conv_lhs => rw [this]
    simp [Units.val_mul]
  have hnc1 : ∀ a : K, (g1 : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) ≠ a • 1 := by
    intro a ha
    apply hnc a
    rw [hg_eq, ha, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h2]
  rcases odd_adjust hσq hσ hK hq hm g1 hg1S hnc1 hx hz l d hd hgeq hdet with
    ⟨c, hc, x', hx', z', hz', l', hl1, hl2, hcg⟩ | ⟨hq2, hr⟩
  · refine Or.inl ⟨c * z0, (SUn σ _).mul_mem hc hz0, x', hx', z', hz', l', hl1, hl2, ?_⟩
    rw [← hcg, hg1]; group
  · refine Or.inr ⟨hq2, ?_⟩
    have hrk : ((g1 : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) - 1).rank =
        ((g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) - 1).rank := by
      rw [hmat]
      have : (z0 : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) * (g : Matrix _ _ K) *
        ((z0⁻¹ : GL (Fin (m + 1 + m)) K) : Matrix _ _ K) - 1 =
        (z0 : Matrix _ _ K) * ((g : Matrix _ _ K) - 1) * ((z0⁻¹ : GL (Fin (m + 1 + m)) K) : Matrix _ _ K) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1]
      rw [this, GLCore.rank_conj_eq _ _ _ h1 h2]
    rw [← hrk]; exact hr

end CFSG.LeanEval.Ore.SUn.Cell
