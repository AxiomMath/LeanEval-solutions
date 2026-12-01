module

public import LeanEval.FiveTransitive.PattonV
public import LeanEval.FiveTransitive.PattonSRTransfer
public import Mathlib.GroupTheory.Index

@[expose] public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Patton

variable {F : Type} [Field F] [Fintype F] {r : ℕ}

/-- **Node P-SR (semiregular case, `d = r + 2 ≥ 5`).** If `V` acts semiregularly on `G/H` (no conjugate of
`H` contains a nonidentity element of `V`) then `H` cannot have index `< (q^d - q)/(q - 1)`.
The extra hypothesis `hidx` is the small-index fact for `SL(d-2, q)`: proper subgroups have index `> q + 1`
(proved in `PattonAsm.index_gt_small`). -/
theorem semiregular_false (hr : 3 ≤ r) (H : Subgroup (SL r F))
    (hsr : ∀ (g : SL r F) (φ : Vz r F), g⁻¹ * tau φ * g ∈ H → φ = 0)
    (hidx : ∀ K : Subgroup (Matrix.SpecialLinearGroup (Fin r) F), K ≠ ⊤ →
      Fintype.card F + 1 < K.index)
    (hlt : H.index * (Fintype.card F - 1) < Fintype.card F ^ (r + 2) - Fintype.card F) : False := by
  have h := SR.core (H.comap (PhiHom r F)) hr (noRankOne_comap H hsr) hidx
  rw [Subgroup.index_comap_of_surjective H PhiHom_surjective] at h
  exact h hlt

end CFSG.Applications.LeanEval.FiveTransitive.Patton
