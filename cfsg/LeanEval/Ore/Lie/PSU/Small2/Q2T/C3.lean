module

public import LeanEval.Ore.Lie.PSU.Small2.Q2T.Conj
public import LeanEval.Ore.Lie.PSU.Small2.Q2T.BaseGL

/-!
# Piece C3: at `q = 2`, `n ≥ 4`, every rank-one `g - 1` element of `SU_n` is a commutator
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3 CFSG.LeanEval.Ore.SUn.Q2T

variable {K : Type} [Field K] [Finite K] {σ : K →+* K}

/-- **C3.** -/
theorem unitary_transvection_comm {n q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : q = 2) (hn : 4 ≤ n) (g : GL (Fin n) K) (hg : g ∈ SUn σ n)
    (hr : ((g : Matrix (Fin n) (Fin n) K) - 1).rank = 1) : IsCommIn (SUn σ n) g := by
  subst hq
  have hK4 : Nat.card K = 4 := by simpa using hK
  have h2 := two_eq_zero_of_card hK4
  obtain ⟨u, hu0, huu, hgx⟩ := transv_of_rank_one hσ hσq h2 hg hr
  obtain ⟨c, hc, hcu⟩ := exists_conj_e0 hσ (exists_ne_of_frobenius_two hσq hK4)
    (exists_beta_two hK4 hσq) (by omega : 3 ≤ n) hu0 huu
  obtain ⟨a, ha, b, hb, t, ht, hab⟩ := base4_comm hK4 hσq
  have key : c * g * c⁻¹ = embG hn t := by
    apply Units.ext
    rw [coe_embG, ht]
    apply mat_ext_mulVec
    intro x
    rw [emb_mT_mulVec hn x]
    set y : Fin n → K := ((c⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ x with hy_def
    have hy : (c : Matrix (Fin n) (Fin n) K) *ᵥ y = x := by
      rw [hy_def, Matrix.mulVec_mulVec, ← Units.val_mul]; simp
    have hfy : hf σ u y = hf σ (ev (i0 (by omega : 3 ≤ n)) : Fin n → K) x := by
      calc hf σ u y = hf σ ((c : Matrix (Fin n) (Fin n) K) *ᵥ u) ((c : Matrix (Fin n) (Fin n) K) *ᵥ y) :=
            (hf_Un σ hc u y).symm
        _ = _ := by rw [hcu, hy]
    have hL : ((c * g * c⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ x =
        (c : Matrix (Fin n) (Fin n) K) *ᵥ ((g : Matrix (Fin n) (Fin n) K) *ᵥ y) := by
      simp only [hy_def, Units.val_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hL, hgx y, Matrix.mulVec_add, Matrix.mulVec_smul, hcu, hy, hfy]
  have hcomm : IsCommIn (SUn σ n) (embG hn t) :=
    ⟨embG hn a, embG_mem hn ha, embG hn b, embG_mem hn hb, by rw [← hab]; simp⟩
  have hc' : c⁻¹ ∈ Un σ n := (Un σ n).inv_mem hc
  have := hcomm.conj_normalizes (c := c⁻¹) (fun x hx => Un_normalizes_SUn σ n hc' hx)
    (fun x hx => by simpa using Un_normalizes_SUn σ n hc hx)
  rw [← key, show c⁻¹ * (c * g * c⁻¹) * c⁻¹⁻¹ = g by group] at this
  exact this

end CFSG.LeanEval.Ore.SUn.Cell
