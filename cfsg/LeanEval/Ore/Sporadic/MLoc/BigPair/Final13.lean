module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.Final13Pairs

/-!
# `HBigPair13` core (generic)
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

/-- **`HBigPair13` core**: no element has order divisible by two distinct primes of
`{13,17,19,23,29,31,41,47,59,71}`. -/
theorem bigpair13_core {M : Type} [Group M] [Finite M] (I : BP13Inputs M) (g : M) :
    ∀ p ∈ bigPrimes13', ∀ q ∈ bigPrimes13', p ∣ orderOf g → q ∣ orderOf g → p = q := by
  have T : ∀ a ∈ bigPrimes13', ∀ b ∈ bigPrimes13', a < b → a ∣ orderOf g → b ∣ orderOf g →
      False := by
    simp only [bigPrimes13', Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) b (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) hlt
    · omega
    · exact I.p13_17 g
    · exact I.p13_19 g
    · exact I.p13_23 g
    · exact I.p13_29 g
    · exact I.p13_31 g
    · exact I.p13_41 g
    · exact I.p13_47 g
    · exact I.p13_59 g
    · exact I.p13_71 g
    · omega
    · omega
    · exact I.p17_19 g
    · exact I.p17_23 g
    · exact I.p17_29 g
    · exact I.p17_31 g
    · exact I.p17_41 g
    · exact I.p17_47 g
    · exact I.p17_59 g
    · exact I.p17_71 g
    · omega
    · omega
    · omega
    · exact I.p19_23 g
    · exact I.p19_29 g
    · exact I.p19_31 g
    · exact I.p19_41 g
    · exact I.p19_47 g
    · exact I.p19_59 g
    · exact I.p19_71 g
    · omega
    · omega
    · omega
    · omega
    · exact I.p23_29 g
    · exact I.p23_31 g
    · exact I.p23_41 g
    · exact I.p23_47 g
    · exact I.p23_59 g
    · exact I.p23_71 g
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact I.p29_31 g
    · exact I.p29_41 g
    · exact I.p29_47 g
    · exact I.p29_59 g
    · exact I.p29_71 g
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact I.p31_41 g
    · exact I.p31_47 g
    · exact I.p31_59 g
    · exact I.p31_71 g
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact I.p41_47 g
    · exact I.p41_59 g
    · exact I.p41_71 g
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact I.p47_59 g
    · exact I.p47_71 g
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact I.p59_71 g
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  intro p hp q hq h1 h2
  rcases lt_trichotomy p q with h | h | h
  · exact (T p hp q hq h h1 h2).elim
  · exact h
  · exact (T q hq p hp h h2 h1).elim

end CFSG.LeanEval.Ore.M.BigPair
