module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FinitePresentationHomology
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

/-! Two independent rational characters yield two integral homology directions. -/

namespace Submission.RationalCharactersHomology

open Submission.FinitePresentationHomology
open Submission.Section7PowerAbelianizationWitness

noncomputable section

/-- A triangular pair of rational characters forces integral first Betti number
at least two in a finitely generated group. -/
theorem hasTwoIntegralHomologyDirections_of_rational_characters
    (G : Type*) [Group G] [Group.FG G]
    (f d : G →* Multiplicative ℚ) (x t : G)
    (hfx : (f x).toAdd ≠ 0) (hdx : (d x).toAdd = 0)
    (hft : (f t).toAdd = 0) (hdt : (d t).toAdd ≠ 0) :
    HasTwoIntegralHomologyDirections G := by
  let A := Additive (Abelianization G)
  have : Group.FG (Abelianization G) :=
    Group.fg_of_surjective (f := (Abelianization.of : G →* Abelianization G))
      (QuotientGroup.mk_surjective :
      Function.Surjective (Abelianization.of : G →* Abelianization G))
  have : AddGroup.FG A := AddGroup.fg_iff_mul_fg.mpr inferInstance
  have : Module.Finite ℤ A := inferInstance
  let fA : A →+ ℚ := (Abelianization.lift f).toAdditiveLeft
  let dA : A →+ ℚ := (Abelianization.lift d).toAdditiveLeft
  let v : Fin 2 → A := ![Additive.ofMul (Abelianization.of x),
    Additive.ofMul (Abelianization.of t)]
  have hv : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hfc := congrArg fA hc
    have hdc := congrArg dA hc
    simp only [Fin.sum_univ_two, map_add, map_zsmul, map_zero] at hfc hdc
    change c 0 • (f x).toAdd + c 1 • (f t).toAdd = 0 at hfc
    change c 0 • (d x).toAdd + c 1 • (d t).toAdd = 0 at hdc
    rw [hft, smul_zero, add_zero] at hfc
    rw [hdx, smul_zero, zero_add] at hdc
    have hc0 : c 0 = 0 := by
      have h := (mul_eq_zero.mp (show (c 0 : ℚ) * (f x).toAdd = 0 by simpa using hfc)).resolve_right hfx
      exact_mod_cast h
    have hc1 : c 1 = 0 := by
      have h := (mul_eq_zero.mp (show (c 1 : ℚ) * (d t).toAdd = 0 by simpa using hdc)).resolve_right hdt
      exact_mod_cast h
    fin_cases i <;> assumption
  have hrank : 2 ≤ Module.finrank ℤ A := by
    simpa using hv.fintype_card_le_finrank
  obtain ⟨q, hq⟩ := exists_surjective_two_coordinates A hrank
  refine ⟨AddMonoidHom.toMultiplicativeRight q, ?_⟩
  intro y
  obtain ⟨z, hz⟩ := hq y.toAdd
  exact ⟨z.toMul, congrArg Multiplicative.ofAdd hz⟩

end

end Submission.RationalCharactersHomology
