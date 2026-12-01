module

public import LeanEval.Ore.Sporadic.M3B.L3B.H9Dat0a
public import LeanEval.Ore.Sporadic.M3B.L3B.H9Dat0b
public import LeanEval.Ore.Sporadic.M3B.L3B.H9Dat0c
public import LeanEval.Ore.Sporadic.M3B.L3B.H9Dat1
public import LeanEval.Ore.Sporadic.M3B.L3B.H9Dat2
public import LeanEval.Ore.Sporadic.M3B.L3B.H9Class

/-!
# The three representatives satisfy the cover predicate

`cover_wRt`: for every subgroup `S ∋ gen1, gen2, gen3`, the three representatives `Wg (wRt t)`
satisfy `CoverP S`.  This assembles the kernel-checked certificates `cert0, cert1, cert2`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B.N3

open CFSG.LeanEval.Ore.M3B

/-- The cover property for the type-`0` representative, assembled from three row-chunks of 243. -/
theorem cover_t0 {S : Subgroup GLt} (h1 : gen1 ∈ S) (h2 : gen2 ∈ S) (h3 : gen3 ∈ S) :
    CoverP S (Wg wR0) := by
  have key := forall_lt_of_chunks (P := fun i => RowOk 6 NL0 Tpl0 CTl0 Tls0.length tab0 i)
    (a := 243) (b := 243) (c := 243) (by simpa using rows0a) rows0b rows0c
  refine coverP_of_cert (tab := tab0) h1 h2 h3 cert0 ?_
  intro i hi
  exact key i (by have : (3 : ℕ) ^ 6 = 243 + 243 + 243 := by norm_num
                  omega)

/-- The cover property for all three representatives `Wg (wRt t)`, `t < 3`. -/
theorem cover_wRt {S : Subgroup GLt} (h1 : gen1 ∈ S) (h2 : gen2 ∈ S) (h3 : gen3 ∈ S) :
    ∀ t < 3, CoverP S (Wg (wRt t)) := by
  intro t ht
  interval_cases t
  · exact cover_t0 h1 h2 h3
  · exact coverP_of_cert h1 h2 h3 cert1 rows1
  · exact coverP_of_cert h1 h2 h3 cert2 rows2

end CFSG.LeanEval.Ore.M3B.N3
