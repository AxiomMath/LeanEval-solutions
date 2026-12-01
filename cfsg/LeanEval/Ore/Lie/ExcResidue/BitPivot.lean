module

public import LeanEval.Ore.Lie.ExcResidue.BitSq

/-!
# Pivot existence (OL1) and the `q = 3` square bit

`PivotAt j V U`: `V = y_j(c) n`, `c ≠ 0`, or `U = q x_j(b)`, `b ≠ 0`.
`pivot_exists` (SORRIED, the real content of the refined Step 1) says every non-central element has
a cell conjugate with a pivot at `j`.  Case A (`α_j(T) ≠ 1`) is proved in `pivotA`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LeanEval.Ore.Chev

variable {τ : Tag} {K : Type} [Field K]

/-- A pivot at the node `j`. -/
@[expose] def PivotAt (τ : Tag) (K : Type) [Field K] (j : Fin τ.rank) (V U : ModGL τ K) : Prop :=
  (∃ (c : K) (n : ModGL τ K), n ∈ NegRad τ K j ∧ V = yUnit τ K j c * n ∧ c ≠ 0) ∨
    (∃ (q : ModGL τ K) (b : K), q ∈ Rad τ K j ∧ U = q * xUnit τ K j b ∧ b ≠ 0)

/-- **Case A.** If `α_j(T) = ε ≠ 1`, a pivot-free state `n T q` is conjugated by `x_j(1)` to a state
with `b = ε⁻¹ - 1 ≠ 0`. -/
theorem pivotA (j : Fin τ.rank) {n T q : ModGL τ K} (hn : n ∈ NegRad τ K j)
    (hT : T ∈ torusGroup τ K) (hq : q ∈ Rad τ K j) (ε : Kˣ)
    (hε : ∀ x : K, T * xUnit τ K j x * T⁻¹ = xUnit τ K j ((ε : K) * x)) (hne : (ε : K) ≠ 1) :
    ∃ V U : ModGL τ K, V ∈ negUnipotent τ K ∧ U ∈ posUnipotent τ K ∧
      xUnit τ K j 1 * (n * T * q) * (xUnit τ K j 1)⁻¹ = V * T * U ∧ PivotAt τ K j V U := by
  set β : K := ((ε⁻¹ : Kˣ) : K) - 1 with hβ
  have hβ0 : β ≠ 0 := by
    intro h
    apply hne
    have : ((ε⁻¹ : Kˣ) : K) = 1 := sub_eq_zero.1 h
    have h2 : (ε : K) * ((ε⁻¹ : Kˣ) : K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [this, mul_one] at h2
    exact h2
  have hTx : T⁻¹ * xUnit τ K j 1 * T = xUnit τ K j (((ε⁻¹ : Kˣ) : K) * 1) := by
    have := hε (((ε⁻¹ : Kˣ) : K))
    calc T⁻¹ * xUnit τ K j 1 * T = T⁻¹ * (xUnit τ K j (((ε : K)) * ((ε⁻¹ : Kˣ) : K))) * T := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      _ = T⁻¹ * (T * xUnit τ K j ((ε⁻¹ : Kˣ) : K) * T⁻¹) * T := by rw [this]
      _ = _ := by group
  have hn' : xUnit τ K j 1 * n * (xUnit τ K j 1)⁻¹ ∈ NegRad τ K j :=
    conj_mem_NegRad (xUnit_mem_levi j _) hn
  have hq' : xUnit τ K j 1 * q * (xUnit τ K j 1)⁻¹ ∈ Rad τ K j :=
    conj_mem_Rad (xUnit_mem_levi j _) hq
  have hq'' : xUnit τ K j β * (xUnit τ K j 1 * q * (xUnit τ K j 1)⁻¹) * (xUnit τ K j β)⁻¹
      ∈ Rad τ K j := conj_mem_Rad (xUnit_mem_levi j _) hq'
  refine ⟨xUnit τ K j 1 * n * (xUnit τ K j 1)⁻¹,
    xUnit τ K j β * (xUnit τ K j 1 * q * (xUnit τ K j 1)⁻¹) * (xUnit τ K j β)⁻¹ * xUnit τ K j β,
    NegRad_le_neg j hn', ?_, ?_, ?_⟩
  · exact mul_mem (Rad_le_pos j hq'') (xUnit_mem_pos j _)
  · have e1 : xUnit τ K j 1 * T * (xUnit τ K j 1)⁻¹ = T * xUnit τ K j β := by
      calc xUnit τ K j 1 * T * (xUnit τ K j 1)⁻¹
          = T * (T⁻¹ * xUnit τ K j 1 * T) * (xUnit τ K j 1)⁻¹ := by group
        _ = T * xUnit τ K j (((ε⁻¹ : Kˣ) : K) * 1) * (xUnit τ K j 1)⁻¹ := by rw [hTx]
        _ = T * (xUnit τ K j (((ε⁻¹ : Kˣ) : K) * 1) * xUnit τ K j (-1)) := by
            rw [xUnit_neg]; group
        _ = _ := by rw [← xUnit_add]; congr 2; rw [hβ]; ring
    calc xUnit τ K j 1 * (n * T * q) * (xUnit τ K j 1)⁻¹
        = (xUnit τ K j 1 * n * (xUnit τ K j 1)⁻¹) * (xUnit τ K j 1 * T * (xUnit τ K j 1)⁻¹) *
            (xUnit τ K j 1 * q * (xUnit τ K j 1)⁻¹) := by group
      _ = (xUnit τ K j 1 * n * (xUnit τ K j 1)⁻¹) * (T * xUnit τ K j β) *
            (xUnit τ K j 1 * q * (xUnit τ K j 1)⁻¹) := by rw [e1]
      _ = _ := by group
  · right
    exact ⟨_, β, hq'', rfl, hβ0⟩

end CFSG.LeanEval.Ore.ExcResidue
