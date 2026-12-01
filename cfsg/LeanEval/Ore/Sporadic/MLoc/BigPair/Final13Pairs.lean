module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.Pair19

/-!
# `HBigPair13` from the blocks (generic in the ambient group)

All word / fact / residual-lemma inputs are collected in `BP13Inputs`; the theorem
`bigpair13_core` combines them.  Open inputs: `h13_17`, `h13_29` (pairs with 13).
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

/-- the set of primes for `HBigPair13` -/
@[expose] def bigPrimes13' : Finset ℕ := {13, 17, 19, 23, 29, 31, 41, 47, 59, 71}

structure BP13Inputs (M : Type) [Group M] [Finite M] : Prop where
  nd : ∀ p ∈ ({17, 19, 23, 29, 31, 41, 47, 59, 71} : Finset ℕ), ¬ p ^ 2 ∣ Nat.card M
  nd13 : ¬ 13 ^ 4 ∣ Nat.card M
  w17 : HasNormWordDvd M 17 16
  w23 : HasNormWordDvd M 23 11
  w29 : HasNormWordDvd M 29 4
  w41 : HasNormWordDvd M 41 8
  w41' : HasNormWordDvd M 41 5
  w59 : HasNormWordDvd M 59 29
  w71 : HasNormWordDvd M 71 5
  f2_29 : NoOrderCommute M 2 29
  f2_41 : NoOrderCommute M 2 41
  f2_59 : NoOrderCommute M 2 59
  f2_71 : NoOrderCommute M 2 71
  f11_13 : NoOrderCommute M 11 13
  f11_17 : NoOrderCommute M 11 17
  f11_29 : NoOrderCommute M 11 29
  f11_59 : NoOrderCommute M 11 59
  f5_13 : NoOrderCommute M 5 13
  f5_23 : NoOrderCommute M 5 23
  g19 : G19Inputs M
  h3147 : ∀ g : M, ∀ p ∈ ({31, 47} : Finset ℕ), ∀ q ∈ bigPrimes13', p ∣ orderOf g →
    q ∣ orderOf g → p = q
  h13_17 : ∀ g : M, 13 ∣ orderOf g → 17 ∣ orderOf g → False
  h13_29 : ∀ g : M, 13 ∣ orderOf g → 29 ∣ orderOf g → False

namespace BP13Inputs

variable {M : Type} [Group M] [Finite M] (I : BP13Inputs M)

include I

theorem p13_17 : ∀ g : M, 13 ∣ orderOf g → 17 ∣ orderOf g → False := I.h13_17

theorem p13_19 : ∀ g : M, 13 ∣ orderOf g → 19 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_19 I.g19 (q := 13) (by norm_num) (by norm_num) (by norm_num) hb ha

theorem p13_23 : ∀ g : M, 13 ∣ orderOf g → 23 ∣ orderOf g → False := by
  intro g ha hb
  obtain ⟨u, v, hu, hv, huv⟩ := orbit_route (p := 23) (q := 13) (m := _) (r := 11) (by norm_num) (by norm_num)
    (by norm_num) I.w23 (by norm_num) (I.nd 23 (by simp)) I.nd13 (by intro d h1 h4; interval_cases d <;> decide) hb ha
  exact I.f11_13 u v hu hv huv.eq

theorem p13_29 : ∀ g : M, 13 ∣ orderOf g → 29 ∣ orderOf g → False := I.h13_29

theorem p13_31 : ∀ g : M, 13 ∣ orderOf g → 31 ∣ orderOf g → False := by
  intro g ha hb
  have := I.h3147 g 31 (by simp) 13 (by simp [bigPrimes13']) hb ha
  omega

theorem p13_41 : ∀ g : M, 13 ∣ orderOf g → 41 ∣ orderOf g → False := by
  intro g ha hb
  obtain ⟨u, v, hu, hv, huv⟩ := orbit_route (p := 41) (q := 13) (m := _) (r := 5) (by norm_num) (by norm_num)
    (by norm_num) I.w41' (by norm_num) (I.nd 41 (by simp)) I.nd13 (by intro d h1 h4; interval_cases d <;> decide) hb ha
  exact I.f5_13 u v hu hv huv.eq

theorem p13_47 : ∀ g : M, 13 ∣ orderOf g → 47 ∣ orderOf g → False := by
  intro g ha hb
  have := I.h3147 g 47 (by simp) 13 (by simp [bigPrimes13']) hb ha
  omega

theorem p13_59 : ∀ g : M, 13 ∣ orderOf g → 59 ∣ orderOf g → False := by
  intro g ha hb
  obtain ⟨u, v, hu, hv, huv⟩ := orbit_route (p := 59) (q := 13) (m := _) (r := 29) (by norm_num) (by norm_num)
    (by norm_num) I.w59 (by norm_num) (I.nd 59 (by simp)) I.nd13 (by intro d h1 h4; interval_cases d <;> decide) hb ha
  have ho := orderOf_mul_of_commute hu hv huv (by norm_num)
  exact I.h13_29 (v * u) (by rw [← huv.eq, ho]; exact Dvd.intro_left _ rfl) (by rw [← huv.eq, ho]; exact Dvd.intro _ rfl)

theorem p13_71 : ∀ g : M, 13 ∣ orderOf g → 71 ∣ orderOf g → False := by
  intro g ha hb
  obtain ⟨u, v, hu, hv, huv⟩ := orbit_route (p := 71) (q := 13) (m := _) (r := 5) (by norm_num) (by norm_num)
    (by norm_num) I.w71 (by norm_num) (I.nd 71 (by simp)) I.nd13 (by intro d h1 h4; interval_cases d <;> decide) hb ha
  exact I.f5_13 u v hu hv huv.eq

theorem p17_19 : ∀ g : M, 17 ∣ orderOf g → 19 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_19 I.g19 (q := 17) (by norm_num) (by norm_num) (by norm_num) hb ha

theorem p17_23 : ∀ g : M, 17 ∣ orderOf g → 23 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_prime' (p := 23) (q := 17) (r := 11) (by norm_num) (by norm_num) (by norm_num) I.w23
    (I.nd 23 (by simp)) (I.nd 17 (by simp)) (by decide +kernel) I.f11_17 hb ha

theorem p17_29 : ∀ g : M, 17 ∣ orderOf g → 29 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_prime' (p := 17) (q := 29) (r := 2) (by norm_num) (by norm_num) (by norm_num) I.w17
    (I.nd 17 (by simp)) (I.nd 29 (by simp)) (by decide +kernel) I.f2_29 ha hb

theorem p17_31 : ∀ g : M, 17 ∣ orderOf g → 31 ∣ orderOf g → False := by
  intro g ha hb
  have := I.h3147 g 31 (by simp) 17 (by simp [bigPrimes13']) hb ha
  omega

theorem p17_41 : ∀ g : M, 17 ∣ orderOf g → 41 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_prime' (p := 17) (q := 41) (r := 2) (by norm_num) (by norm_num) (by norm_num) I.w17
    (I.nd 17 (by simp)) (I.nd 41 (by simp)) (by decide +kernel) I.f2_41 ha hb

theorem p17_47 : ∀ g : M, 17 ∣ orderOf g → 47 ∣ orderOf g → False := by
  intro g ha hb
  have := I.h3147 g 47 (by simp) 17 (by simp [bigPrimes13']) hb ha
  omega

theorem p17_59 : ∀ g : M, 17 ∣ orderOf g → 59 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_prime' (p := 17) (q := 59) (r := 2) (by norm_num) (by norm_num) (by norm_num) I.w17
    (I.nd 17 (by simp)) (I.nd 59 (by simp)) (by decide +kernel) I.f2_59 ha hb

theorem p17_71 : ∀ g : M, 17 ∣ orderOf g → 71 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_prime' (p := 17) (q := 71) (r := 2) (by norm_num) (by norm_num) (by norm_num) I.w17
    (I.nd 17 (by simp)) (I.nd 71 (by simp)) (by decide +kernel) I.f2_71 ha hb

theorem p19_23 : ∀ g : M, 19 ∣ orderOf g → 23 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_19 I.g19 (q := 23) (by norm_num) (by norm_num) (by norm_num) ha hb

theorem p19_29 : ∀ g : M, 19 ∣ orderOf g → 29 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_19 I.g19 (q := 29) (by norm_num) (by norm_num) (by norm_num) ha hb

theorem p19_31 : ∀ g : M, 19 ∣ orderOf g → 31 ∣ orderOf g → False := by
  intro g ha hb
  have := I.h3147 g 31 (by simp) 19 (by simp [bigPrimes13']) hb ha
  omega

theorem p19_41 : ∀ g : M, 19 ∣ orderOf g → 41 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_19 I.g19 (q := 41) (by norm_num) (by norm_num) (by norm_num) ha hb

theorem p19_47 : ∀ g : M, 19 ∣ orderOf g → 47 ∣ orderOf g → False := by
  intro g ha hb
  have := I.h3147 g 47 (by simp) 19 (by simp [bigPrimes13']) hb ha
  omega

theorem p19_59 : ∀ g : M, 19 ∣ orderOf g → 59 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_19 I.g19 (q := 59) (by norm_num) (by norm_num) (by norm_num) ha hb

theorem p19_71 : ∀ g : M, 19 ∣ orderOf g → 71 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_19 I.g19 (q := 71) (by norm_num) (by norm_num) (by norm_num) ha hb

theorem p23_29 : ∀ g : M, 23 ∣ orderOf g → 29 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_prime' (p := 23) (q := 29) (r := 11) (by norm_num) (by norm_num) (by norm_num) I.w23
    (I.nd 23 (by simp)) (I.nd 29 (by simp)) (by decide +kernel) I.f11_29 ha hb

theorem p23_31 : ∀ g : M, 23 ∣ orderOf g → 31 ∣ orderOf g → False := by
  intro g ha hb
  have := I.h3147 g 31 (by simp) 23 (by simp [bigPrimes13']) hb ha
  omega

theorem p23_41 : ∀ g : M, 23 ∣ orderOf g → 41 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_prime' (p := 41) (q := 23) (r := 5) (by norm_num) (by norm_num) (by norm_num) I.w41'
    (I.nd 41 (by simp)) (I.nd 23 (by simp)) (by decide +kernel) I.f5_23 hb ha

theorem p23_47 : ∀ g : M, 23 ∣ orderOf g → 47 ∣ orderOf g → False := by
  intro g ha hb
  have := I.h3147 g 47 (by simp) 23 (by simp [bigPrimes13']) hb ha
  omega

theorem p23_59 : ∀ g : M, 23 ∣ orderOf g → 59 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_prime' (p := 23) (q := 59) (r := 11) (by norm_num) (by norm_num) (by norm_num) I.w23
    (I.nd 23 (by simp)) (I.nd 59 (by simp)) (by decide +kernel) I.f11_59 ha hb

theorem p23_71 : ∀ g : M, 23 ∣ orderOf g → 71 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_prime' (p := 71) (q := 23) (r := 5) (by norm_num) (by norm_num) (by norm_num) I.w71
    (I.nd 71 (by simp)) (I.nd 23 (by simp)) (by decide +kernel) I.f5_23 hb ha

theorem p29_31 : ∀ g : M, 29 ∣ orderOf g → 31 ∣ orderOf g → False := by
  intro g ha hb
  have := I.h3147 g 31 (by simp) 29 (by simp [bigPrimes13']) hb ha
  omega

theorem p29_41 : ∀ g : M, 29 ∣ orderOf g → 41 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_prime' (p := 41) (q := 29) (r := 2) (by norm_num) (by norm_num) (by norm_num) I.w41
    (I.nd 41 (by simp)) (I.nd 29 (by simp)) (by decide +kernel) I.f2_29 hb ha

theorem p29_47 : ∀ g : M, 29 ∣ orderOf g → 47 ∣ orderOf g → False := by
  intro g ha hb
  have := I.h3147 g 47 (by simp) 29 (by simp [bigPrimes13']) hb ha
  omega

theorem p29_59 : ∀ g : M, 29 ∣ orderOf g → 59 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_prime' (p := 29) (q := 59) (r := 2) (by norm_num) (by norm_num) (by norm_num) I.w29
    (I.nd 29 (by simp)) (I.nd 59 (by simp)) (by decide +kernel) I.f2_59 ha hb

theorem p29_71 : ∀ g : M, 29 ∣ orderOf g → 71 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_prime' (p := 29) (q := 71) (r := 2) (by norm_num) (by norm_num) (by norm_num) I.w29
    (I.nd 29 (by simp)) (I.nd 71 (by simp)) (by decide +kernel) I.f2_71 ha hb

theorem p31_41 : ∀ g : M, 31 ∣ orderOf g → 41 ∣ orderOf g → False := by
  intro g ha hb
  have := I.h3147 g 31 (by simp) 41 (by simp [bigPrimes13']) ha hb
  omega

theorem p31_47 : ∀ g : M, 31 ∣ orderOf g → 47 ∣ orderOf g → False := by
  intro g ha hb
  have := I.h3147 g 31 (by simp) 47 (by simp [bigPrimes13']) ha hb
  omega

theorem p31_59 : ∀ g : M, 31 ∣ orderOf g → 59 ∣ orderOf g → False := by
  intro g ha hb
  have := I.h3147 g 31 (by simp) 59 (by simp [bigPrimes13']) ha hb
  omega

theorem p31_71 : ∀ g : M, 31 ∣ orderOf g → 71 ∣ orderOf g → False := by
  intro g ha hb
  have := I.h3147 g 31 (by simp) 71 (by simp [bigPrimes13']) ha hb
  omega

theorem p41_47 : ∀ g : M, 41 ∣ orderOf g → 47 ∣ orderOf g → False := by
  intro g ha hb
  have := I.h3147 g 47 (by simp) 41 (by simp [bigPrimes13']) hb ha
  omega

theorem p41_59 : ∀ g : M, 41 ∣ orderOf g → 59 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_prime' (p := 41) (q := 59) (r := 2) (by norm_num) (by norm_num) (by norm_num) I.w41
    (I.nd 41 (by simp)) (I.nd 59 (by simp)) (by decide +kernel) I.f2_59 ha hb

theorem p41_71 : ∀ g : M, 41 ∣ orderOf g → 71 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_prime' (p := 41) (q := 71) (r := 2) (by norm_num) (by norm_num) (by norm_num) I.w41
    (I.nd 41 (by simp)) (I.nd 71 (by simp)) (by decide +kernel) I.f2_71 ha hb

theorem p47_59 : ∀ g : M, 47 ∣ orderOf g → 59 ∣ orderOf g → False := by
  intro g ha hb
  have := I.h3147 g 47 (by simp) 59 (by simp [bigPrimes13']) ha hb
  omega

theorem p47_71 : ∀ g : M, 47 ∣ orderOf g → 71 ∣ orderOf g → False := by
  intro g ha hb
  have := I.h3147 g 47 (by simp) 71 (by simp [bigPrimes13']) ha hb
  omega

theorem p59_71 : ∀ g : M, 59 ∣ orderOf g → 71 ∣ orderOf g → False := by
  intro g ha hb
  exact pair_chain' (p := 59) (q := 71) (r := 29) (by norm_num) (by norm_num) (by norm_num) I.w59
    (I.nd 59 (by simp)) (I.nd 71 (by simp)) (by decide +kernel) (by norm_num) I.p29_71 ha hb

end BP13Inputs



end CFSG.LeanEval.Ore.M.BigPair
