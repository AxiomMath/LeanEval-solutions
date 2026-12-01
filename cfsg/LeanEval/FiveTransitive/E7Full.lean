module

public import LeanEval.FiveTransitive.E7KData
public import LeanEval.FiveTransitive.KRadFinal

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

/-- **Orbit bound for `E7(q)`.**  Every faithful action of the adjoint group of type `E7`
over `F` on a finite set has an orbit of size at least `2 |F|^25`. -/
theorem e7_full_orbit_ge {F : Type} [Field F] [Fintype F] {Ω : Type} [Finite Ω]
    [MulAction (adjointGroup Tag.E7 F) Ω]
    (hfaith : ∀ g : adjointGroup Tag.E7 F, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, 2 * Fintype.card F ^ 25 ≤ (MulAction.orbit (adjointGroup Tag.E7 F) y).ncard := by
  obtain ⟨y, hy⟩ := e7KData.full_orbit_ge hfaith
  refine ⟨y, le_trans (le_of_eq ?_) hy⟩
  show 2 * Fintype.card F ^ 25 = 2 * Fintype.card F ^ (9) * Fintype.card F ^ (16)
  rw [mul_assoc, ← pow_add]
