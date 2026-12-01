module

public import LeanEval.FiveTransitive.E8KData
public import LeanEval.FiveTransitive.KRadFinal

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

/-- **Orbit bound for `E8(q)`.**  Every faithful action of the adjoint group of type `E8`
over `F` on a finite set has an orbit of size at least `2 |F|^45`. -/
theorem e8_full_orbit_ge {F : Type} [Field F] [Fintype F] {Ω : Type} [Finite Ω]
    [MulAction (adjointGroup Tag.E8 F) Ω]
    (hfaith : ∀ g : adjointGroup Tag.E8 F, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, 2 * Fintype.card F ^ 45 ≤ (MulAction.orbit (adjointGroup Tag.E8 F) y).ncard := by
  obtain ⟨y, hy⟩ := e8KData.full_orbit_ge hfaith
  refine ⟨y, le_trans (le_of_eq ?_) hy⟩
  show 2 * Fintype.card F ^ 45 = 2 * Fintype.card F ^ (17) * Fintype.card F ^ (28)
  rw [mul_assoc, ← pow_add]
