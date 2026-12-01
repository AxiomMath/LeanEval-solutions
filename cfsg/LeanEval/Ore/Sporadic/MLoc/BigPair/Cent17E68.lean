module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.WordsLemma
public import LeanEval.Ore.Sporadic.MLoc.BigPair.W68.Main

/-!
# BigPair: an element of order `68` in the Monster

`W68.w68` (kernel-checked, `kd_all`) gives a dense word `wx` (a product of `6` letter pairs) with
`gw (wx^68) = 1`, `gw (wx^34) ≠ 1`, `gw (wx^4) ≠ 1`.  Since the proper divisors of `68` divide `34`
or `4`, `gw wx` has order `68`.  (Class `68A` lies in `C(17A) = 17 × L₃(2)`.)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000
-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.AxisCount CFSG.Monster.Generated CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68

/-- an element with `x^68 = 1`, `x^34 ≠ 1`, `x^4 ≠ 1` has order `68`. -/
theorem orderOf_eq_68 {G : Type*} [Monoid G] {x : G} (h : x ^ 68 = 1) (h34 : x ^ 34 ≠ 1)
    (h4 : x ^ 4 ≠ 1) : orderOf x = 68 := by
  have hd : orderOf x ∣ 68 := orderOf_dvd_of_pow_eq_one h
  have hm : orderOf x ∈ Nat.divisors 68 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
  have hdiv : Nat.divisors 68 = {1, 2, 4, 17, 34, 68} := by decide
  rw [hdiv] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with hm | hm | hm | hm | hm | hm
  · exact absurd (by rw [← orderOf_dvd_iff_pow_eq_one, hm]; norm_num) h4
  · exact absurd (by rw [← orderOf_dvd_iff_pow_eq_one, hm]; norm_num) h4
  · exact absurd (by rw [← orderOf_dvd_iff_pow_eq_one, hm]) h4
  · exact absurd (by rw [← orderOf_dvd_iff_pow_eq_one, hm]; norm_num) h34
  · exact absurd (by rw [← orderOf_dvd_iff_pow_eq_one, hm]) h34
  · exact hm

theorem e68_h0 : gw (List.replicate 68 wx).flatten = gw [] := eq_gw w68.1 rfl rfl
theorem e68_h1 : gw (List.replicate 34 wx).flatten ≠ gw [] := ne_gw w68.2.1 rfl rfl
theorem e68_h2 : gw (List.replicate 4 wx).flatten ≠ gw [] := ne_gw w68.2.2 rfl rfl

/-- The Monster (`Gmat`) has an element of order `68` (class `68A`, in `C(17A) = 17 × L₃(2)`). -/
theorem exists_orderOf_68 : ∃ e : Gmat, orderOf e = 68 := by
  refine ⟨gw wx, orderOf_eq_68 ?_ ?_ ?_⟩
  · have := e68_h0; rwa [gw_rep, gw_nil] at this
  · have := e68_h1; rwa [gw_rep, gw_nil] at this
  · have := e68_h2; rwa [gw_rep, gw_nil] at this

end CFSG.LeanEval.Ore.M.BigPair
