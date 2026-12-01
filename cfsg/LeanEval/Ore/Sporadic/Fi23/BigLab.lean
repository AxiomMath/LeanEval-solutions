module

public import LeanEval.Ore.Sporadic.Fi23.BigPath

/-!
# Fi23 × CertKitBig: the structural labelling `lab p q = [p = q] + [d_p d_q = d_q d_p]`

The 31671 points are the conjugates `d_p = conjPt p` of the involution `d`; `ρ g` acts by
conjugation (`conjPt_idx`).  The label is invariant under the whole of `Gp` (no tables).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi23 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native
  CFSG.Perm CFSG.Perm.Native CFSG.KD.Fi23K CFSG.KC.Fi23K CFSG.Sporadic.Fi23.Native CFSG.KS.PEnum

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Classical in
/-- semantic label -/
@[expose] def labS (p q : ℕ) : ℕ :=
  (if p = q then 1 else 0) + (if conjPt p * conjPt q = conjPt q * conjPt p then 1 else 0)

/-- Conjugates `g c g⁻¹` and `g c' g⁻¹` commute iff `c` and `c'` commute. -/
theorem conj_comm_iff' {G : Type*} [Group G] (g c c' : G) :
    g * c * g⁻¹ * (g * c' * g⁻¹) = g * c' * g⁻¹ * (g * c * g⁻¹) ↔ c * c' = c' * c := by
  have e1 : g * c * g⁻¹ * (g * c' * g⁻¹) = g * (c * c') * g⁻¹ := by group
  have e2 : g * c' * g⁻¹ * (g * c * g⁻¹) = g * (c' * c) * g⁻¹ := by group
  rw [e1, e2]
  constructor
  · intro e; simpa using e
  · intro e; rw [e]

/-- Conjugating the point `conjPt k` by `g` gives the point `conjPt (idx 31671 g k)`, where `idx` is the induced action on indices. -/
theorem conjPt_idx' (g : J) {k : ℕ} (hk : k < 31671) :
    g * conjPt k * g⁻¹ = conjPt (idx 31671 g k) :=
  (idx_eq_iff hk (idx_lt g hk)).1 rfl

/-- The index action `idx 31671 g` is injective on indices below `31671`. -/
theorem idx_injective (g : J) {p q : ℕ} (hp : p < 31671) (hq : q < 31671)
    (h : idx 31671 g p = idx 31671 g q) : p = q := by
  rw [idx_of_lt g hp, idx_of_lt g hq] at h
  have := smul_left_cancel g (Fin.ext h)
  exact congrArg Fin.val this

/-- The semantic label `labS` is invariant under the index action of every `g : J`. -/
theorem labS_idx (g : J) {p q : ℕ} (hp : p < 31671) (hq : q < 31671) :
    labS (idx 31671 g p) (idx 31671 g q) = labS p q := by
  unfold labS
  rw [← conjPt_idx' g hp, ← conjPt_idx' g hq]
  have : (idx 31671 g p = idx 31671 g q) ↔ p = q :=
    ⟨idx_injective g hp hq, fun h => by rw [h]⟩
  simp only [this, conj_comm_iff' g]

/-- `labS` is invariant under `Gp` (this is `Setup.lab_inv`). -/
theorem labS_inv : ∀ σ ∈ Gp, ∀ p q : ℕ, p < 31671 → q < 31671 →
    labS (app σ p) (app σ q) = labS p q := by
  intro σ hσ p q hp hq
  obtain ⟨g, rfl⟩ := (mem_Gp_iff σ).1 hσ
  have e : ∀ r, r < 31671 → app (ρ g) r = idx 31671 g r := fun r hr => by
    simp [app, hr, ρ_val g r hr]
  rw [e p hp, e q hq]
  exact labS_idx g hp hq

end CFSG.LeanEval.Ore.Fi23S
