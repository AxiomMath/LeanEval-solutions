module

public import LeanEval.FiveTransitive.F4M

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
open scoped commutatorElement

namespace F4C

variable {F : Type} [Field F] [CharP F 2]

/-- **Orbit bound for `F4(2^f)`:** a faithful action of the adjoint group has an orbit of size
at least `q⁸`. -/
theorem f4_orbit_ge_even [Fintype F] {Ω : Type} [Finite Ω]
    [MulAction (adjointGroup Tag.F4 F) Ω]
    (hfaith : ∀ g : adjointGroup Tag.F4 F, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, Fintype.card F * Fintype.card F ^ 4 * (Fintype.card F * Fintype.card F ^ 2) ≤
      (MulAction.orbit (adjointGroup Tag.F4 F) y).ncard := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Finite (Module.End F (RootModule Tag.F4 F)) := Module.finite_of_finite F
  haveI : Finite (adjointGroup Tag.F4 F) := inferInstance
  have hcard : Nat.card (f4D1 F).E = Fintype.card F ^ (Fintype.card (Fin 14) + 1) := by
    rw [card_E1]; simp
  have hn : (f4D1 F).nP = 8 := nP_f4D1
  have key := (f4D1 F).orbit_bound (p := 2) (Ω := Ω) ((f4D1 F).Dgrp) (L1 F)
    (Fintype.card F * Fintype.card F ^ 2) hcard L1_le_Dgrp (fun d hd => hd.1) (fun d hd => hd.2.1)
    (fun d hd => hd.2.2) ((f4D1 F).hconj_of_scaling _ hlam1) L1_central
    (fun N hN hne => L1_index_ge N hN hne)
    (fun Z0 hZ0 hne S hS hc hst => hirr1 Z0 hZ0 hne S hS hc hst)
    (by
      rw [hn]
      have hq : 1 ≤ Fintype.card F := Fintype.card_pos
      calc Fintype.card F * Fintype.card F ^ 2 = Fintype.card F ^ 3 := by ring
        _ ≤ Fintype.card F ^ (8 / 2) := Nat.pow_le_pow_right hq (by norm_num))
    hfaith
  rw [hn] at key
  simpa using key

end F4C

end CFSG.Applications.LeanEval.FiveTransitive
