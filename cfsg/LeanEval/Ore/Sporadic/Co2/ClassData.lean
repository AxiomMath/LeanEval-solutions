module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.Sporadic.Co2
public import LeanEval.Ore.Sporadic.Co2.Final
public import LeanEval.Ore.Sporadic.Co2.Assemble
public import LeanEval.Ore.Sporadic.ClassCover

public section

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0
set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic

/-- Sub-statement 1 (order). `|Co2| = 2^18·3^6·5^3·7·11·23`. The corpus gives `≤` via the
presentation (`Certificates.Kernel.VecCert.Co2Final.card_J_le`); `≥` via an orbit-stabiliser chain
on vectors / the 2300-point action (`CFSG.Monster.B.Co2.*`). -/
theorem co2_card [Finite (Carrier .Co2)] [IsSimpleGroup (Carrier .Co2)]
    (hnc : ¬ IsMulCommutative (Carrier .Co2)) : Nat.card (Carrier .Co2) = 42305421312000 :=
  CFSG.Sporadic.Co2.card_Co2

/-- Sub-statement 2 (class data, 60 classes of Co2). Representatives `r i` (to be given as words in
the two generators, kernel-checked in the 22×22 matrix model over `ZMod 2`), pairwise non-conjugate
(distinguished by element order / fixed-space dimensions of powers), each a commutator
(witness `[a,b] = r i` with `a, b` words), with certified upper bounds `c i` on `|C(r i)|`
(the true centraliser orders from the Atlas) such that `Σ_i |G| / c i ≥ |G|`. -/
theorem co2_class_data [Finite (Carrier .Co2)] [IsSimpleGroup (Carrier .Co2)]
    (hnc : ¬ IsMulCommutative (Carrier .Co2)) :
    ∃ (r : Fin 60 → Carrier .Co2) (c : Fin 60 → ℕ),
      (∀ i, 0 < c i) ∧ (∀ i, Nat.card (Subgroup.centralizer {r i}) ≤ c i) ∧
      (∀ i j, i ≠ j → ¬ IsConj (r i) (r j)) ∧
      42305421312000 ≤ ∑ i, 42305421312000 / c i ∧
      (∀ i, r i ∈ commutatorSet (Carrier .Co2)) := by
  obtain ⟨r, c, hc, hcent, hnc, hsum, hcomm⟩ := Co2M.Collect.co2_class_data_J
  exact @Co2M.assemble (Carrier .Co2) (CFSG.Sporadic.SmallF2.J Co2M.DD) inferInstance inferInstance Co2M.eqvD r c hc hcent hnc hsum hcomm


end CFSG.LeanEval.Ore
