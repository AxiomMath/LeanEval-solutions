module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7PowerAbelianizationWitness
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SchreierCocycle

@[expose] public section

open Group

namespace Submission.Section7IndexFive

open AbsoluteProfiniteRigidity.Section7Presentation
open Submission.BianchiPresentationGenerators
open Submission.Section7PowerAbelianizationWitness
open Submission.Section7SchreierCocycle

noncomputable section

universe u v w

/-- The order-three generator in the canonical transitive degree-five
permutation model. -/
def indexFiveX : Equiv.Perm (Fin 5) :=
  Equiv.swap 2 3 * Equiv.swap 3 4

/-- The first involutory generator in the canonical degree-five model. -/
def indexFiveY : Equiv.Perm (Fin 5) :=
  Equiv.swap 1 2 * Equiv.swap 3 4

/-- The second involutory generator in the canonical degree-five model. -/
def indexFiveZ : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 2 * Equiv.swap 3 4

/-- For relator triples of degree five, transitivity is equivalent to the
decidable condition that the generators have no common fixed point. -/
def IsTransitiveFinFiveTriple
    (a b c : Equiv.Perm (Fin 5)) : Prop :=
  ∀ i : Fin 5, a i ≠ i ∨ b i ≠ i ∨ c i ≠ i

/-- Every nonidentity permutation of degree five whose cube is one is
conjugate to the chosen three-cycle. -/
theorem finFive_orderThree_normalForm :
    ∀ a : Equiv.Perm (Fin 5), a ^ 3 = 1 → a ≠ 1 →
      ∃ e : Equiv.Perm (Fin 5), e.permCongr a = indexFiveX := by
  intro a ha hane
  have hdiv : orderOf a ∣ 3 := orderOf_dvd_of_pow_eq_one ha
  have horder : orderOf a = 3 := by
    rcases Nat.prime_three.eq_one_or_self_of_dvd (orderOf a) hdiv with h | h
    · exact (hane (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have haCycle : a.IsCycle := by
    apply Equiv.Perm.isCycle_of_prime_order'
    · simpa [horder] using Nat.prime_three
    · simp [horder]
  have hxthree : indexFiveX.IsThreeCycle := by
    rw [indexFiveX, Equiv.swap_comm 2 3]
    exact Equiv.Perm.isThreeCycle_swap_mul_swap_same
      (a := (3 : Fin 5)) (b := 2) (c := 4)
      (by decide) (by decide) (by decide)
  have hxCycle : indexFiveX.IsCycle := hxthree.isCycle
  have hsupport : a.support.card = indexFiveX.support.card := by
    calc
      a.support.card = orderOf a := haCycle.orderOf.symm
      _ = 3 := horder
      _ = indexFiveX.support.card := hxthree.card_support.symm
  rcases haCycle.isConj hxCycle hsupport with ⟨e, he⟩
  refine ⟨(e : Equiv.Perm (Fin 5)), ?_⟩
  rw [Equiv.permCongr_eq_mul]
  calc
    (e : Equiv.Perm (Fin 5)) * a * (e : Equiv.Perm (Fin 5))⁻¹ =
        indexFiveX * (e : Equiv.Perm (Fin 5)) *
          (e : Equiv.Perm (Fin 5))⁻¹ :=
      congrArg (fun t : Equiv.Perm (Fin 5) =>
        t * (e : Equiv.Perm (Fin 5))⁻¹) he.eq
    _ = indexFiveX := by simp

/-- The four remaining compatible involutions, named by the images of
`0` and `1`. -/
def indexFiveB03 : Equiv.Perm (Fin 5) :=
  Equiv.swap 1 3 * Equiv.swap 2 4

def indexFiveB04 : Equiv.Perm (Fin 5) :=
  Equiv.swap 1 4 * Equiv.swap 2 3

def indexFiveB31 : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 3 * Equiv.swap 2 4

def indexFiveB41 : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 4 * Equiv.swap 2 3


macro "finFive_compatible_pair_proof" b:ident h0:ident h1:ident hb:ident hba:ident : term =>
  `(by
    have hinj1 {i j : Fin 5} (hij : i ≠ j) : $b i ≠ $b j :=
      fun h ↦ hij (Equiv.injective $b h)
    have hb0 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 0) $hb
    have hb1 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 1) $hb
    have hb2 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 2) $hb
    have hb3 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 3) $hb
    have hb4 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 4) $hb
    have h01 : $b 0 ≠ $b 1 := hinj1 (by decide)
    simp_all only
    all_goals
      have hb0 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 0) $hb
      have hb1 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 1) $hb
      have hb2 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 2) $hb
      have hb3 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 3) $hb
      have hb4 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 4) $hb
      simp_all [pow_two, Equiv.Perm.mul_apply]
    all_goals
      generalize h2 : $b 2 = i2
      fin_cases i2
    all_goals
      have hinj2 {i j : Fin 5} (hij : i ≠ j) : $b i ≠ $b j :=
        fun h ↦ hij (Equiv.injective $b h)
      have h02 : $b 0 ≠ $b 2 := hinj2 (by decide)
      have h12 : $b 1 ≠ $b 2 := hinj2 (by decide)
      simp_all only
    all_goals
      have hb0 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 0) $hb
      have hb1 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 1) $hb
      have hb2 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 2) $hb
      have hb3 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 3) $hb
      have hb4 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 4) $hb
      simp_all [pow_two, Equiv.Perm.mul_apply]
    all_goals
      generalize h3 : $b 3 = i3
      fin_cases i3
    all_goals
      have hinj3 {i j : Fin 5} (hij : i ≠ j) : $b i ≠ $b j :=
        fun h ↦ hij (Equiv.injective $b h)
      have h03 : $b 0 ≠ $b 3 := hinj3 (by decide)
      have h13 : $b 1 ≠ $b 3 := hinj3 (by decide)
      have h23 : $b 2 ≠ $b 3 := hinj3 (by decide)
      simp_all only
    all_goals
      have hb0 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 0) $hb
      have hb1 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 1) $hb
      have hb2 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 2) $hb
      have hb3 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 3) $hb
      have hb4 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 4) $hb
      simp_all [pow_two, Equiv.Perm.mul_apply]
    all_goals
      generalize h4 : $b 4 = i4
      fin_cases i4
    all_goals
      have hinj4 {i j : Fin 5} (hij : i ≠ j) : $b i ≠ $b j :=
        fun h ↦ hij (Equiv.injective $b h)
      have h04 : $b 0 ≠ $b 4 := hinj4 (by decide)
      have h14 : $b 1 ≠ $b 4 := hinj4 (by decide)
      have h24 : $b 2 ≠ $b 4 := hinj4 (by decide)
      have h34 : $b 3 ≠ $b 4 := hinj4 (by decide)
      simp_all only
    all_goals
      have hmap0 := $h0
      have hmap1 := $h1
      have hb0 : $b ($b 0) = 0 := by
        have h := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 0) $hb
        simpa only [pow_two, Equiv.Perm.mul_apply,
          Equiv.Perm.one_apply] using h
      have hb1 : $b ($b 1) = 1 := by
        have h := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 1) $hb
        simpa only [pow_two, Equiv.Perm.mul_apply,
          Equiv.Perm.one_apply] using h
      have hb2 : $b ($b 2) = 2 := by
        have h := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 2) $hb
        simpa only [pow_two, Equiv.Perm.mul_apply,
          Equiv.Perm.one_apply] using h
      have hb3 : $b ($b 3) = 3 := by
        have h := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 3) $hb
        simpa only [pow_two, Equiv.Perm.mul_apply,
          Equiv.Perm.one_apply] using h
      have hb4 : $b ($b 4) = 4 := by
        have h := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 4) $hb
        simpa only [pow_two, Equiv.Perm.mul_apply,
          Equiv.Perm.one_apply] using h
      simp [hmap0, hmap1, h2, h3, h4] at hb0 hb1 hb2 hb3 hb4
    all_goals
      have hba0 : (($b * indexFiveX⁻¹) ^ 3) 0 = 0 := by
        have h := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 0) $hba
        simpa only [Equiv.Perm.one_apply] using h
      have hba1 : (($b * indexFiveX⁻¹) ^ 3) 1 = 1 := by
        have h := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 1) $hba
        simpa only [Equiv.Perm.one_apply] using h
      have hba2 : (($b * indexFiveX⁻¹) ^ 3) 2 = 2 := by
        have h := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 2) $hba
        simpa only [Equiv.Perm.one_apply] using h
      have hba3 : (($b * indexFiveX⁻¹) ^ 3) 3 = 3 := by
        have h := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 3) $hba
        simpa only [Equiv.Perm.one_apply] using h
      have hba4 : (($b * indexFiveX⁻¹) ^ 3) 4 = 4 := by
        have h := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 4) $hba
        simpa only [Equiv.Perm.one_apply] using h
      simp [indexFiveX, pow_succ, Equiv.Perm.mul_apply,
        Equiv.swap_apply_def, hmap0, hmap1, h2, h3, h4] at hba0 hba1 hba2 hba3 hba4
    all_goals
      by_cases hp01 : $b 0 = 0 ∧ $b 1 = 1
      · left
        apply Equiv.ext
        intro i
        fin_cases i <;> simp_all
      by_cases hp02 : $b 0 = 0 ∧ $b 1 = 2
      · right; left
        apply Equiv.ext
        intro i
        fin_cases i <;> simp_all [indexFiveY, Equiv.swap_apply_def]
      by_cases hp03 : $b 0 = 0 ∧ $b 1 = 3
      · right; right; left
        apply Equiv.ext
        intro i
        fin_cases i <;> simp_all [indexFiveB03, Equiv.swap_apply_def]
      by_cases hp04 : $b 0 = 0 ∧ $b 1 = 4
      · right; right; right; left
        apply Equiv.ext
        intro i
        fin_cases i <;> simp_all [indexFiveB04, Equiv.swap_apply_def]
      by_cases hp21 : $b 0 = 2 ∧ $b 1 = 1
      · right; right; right; right; left
        apply Equiv.ext
        intro i
        fin_cases i <;> simp_all [indexFiveZ, Equiv.swap_apply_def]
      by_cases hp31 : $b 0 = 3 ∧ $b 1 = 1
      · right; right; right; right; right; left
        apply Equiv.ext
        intro i
        fin_cases i <;> simp_all [indexFiveB31, Equiv.swap_apply_def]
      by_cases hp41 : $b 0 = 4 ∧ $b 1 = 1
      · right; right; right; right; right; right
        apply Equiv.ext
        intro i
        fin_cases i <;> simp_all [indexFiveB41, Equiv.swap_apply_def]
      · exfalso
        simp_all)

macro "solve_finFive_compatible_pair" b:ident h0:ident h1:ident hb:ident hba:ident : tactic =>
  `(tactic| exact finFive_compatible_pair_proof $b $h0 $h1 $hb $hba)

private theorem finFive_fixedX_compatible_cases_at_00
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 0) (h1 : b 1 = 0)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_01
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 0) (h1 : b 1 = 1)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_02
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 0) (h1 : b 1 = 2)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_03
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 0) (h1 : b 1 = 3)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_04
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 0) (h1 : b 1 = 4)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_10
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 1) (h1 : b 1 = 0)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_11
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 1) (h1 : b 1 = 1)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_12
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 1) (h1 : b 1 = 2)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_13
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 1) (h1 : b 1 = 3)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_14
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 1) (h1 : b 1 = 4)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_20
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 2) (h1 : b 1 = 0)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_21
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 2) (h1 : b 1 = 1)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_22
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 2) (h1 : b 1 = 2)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_23
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 2) (h1 : b 1 = 3)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_24
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 2) (h1 : b 1 = 4)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_30
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 3) (h1 : b 1 = 0)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_31
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 3) (h1 : b 1 = 1)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_32
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 3) (h1 : b 1 = 2)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_33
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 3) (h1 : b 1 = 3)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_34
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 3) (h1 : b 1 = 4)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_40
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 4) (h1 : b 1 = 0)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_41
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 4) (h1 : b 1 = 1)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_42
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 4) (h1 : b 1 = 2)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_43
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 4) (h1 : b 1 = 3)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba

private theorem finFive_fixedX_compatible_cases_at_44
    (b : Equiv.Perm (Fin 5)) (h0 : b 0 = 4) (h1 : b 1 = 4)
    (hb : b ^ 2 = 1) (hba : (b * indexFiveX⁻¹) ^ 3 = 1) :
    b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨ b = indexFiveB04 ∨
      b = indexFiveZ ∨ b = indexFiveB31 ∨ b = indexFiveB41 := by
  solve_finFive_compatible_pair b h0 h1 hb hba


/-- Staged pointwise elimination of compatible involutions.  Enumerating
successive images and using injectivity after each stage keeps every finite
goal small; only the seven listed involutions survive the two relators. -/
private theorem finFive_fixedX_compatible_cases :
    ∀ b : Equiv.Perm (Fin 5), b ^ 2 = 1 →
      (b * indexFiveX⁻¹) ^ 3 = 1 →
      b = 1 ∨ b = indexFiveY ∨ b = indexFiveB03 ∨
        b = indexFiveB04 ∨ b = indexFiveZ ∨
        b = indexFiveB31 ∨ b = indexFiveB41 := by
  intro b hb hba
  generalize h0 : b 0 = i0
  fin_cases i0 <;>
    generalize h1 : b 1 = i1 <;>
    fin_cases i1
  all_goals
    first
    | exact finFive_fixedX_compatible_cases_at_00 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_01 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_02 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_03 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_04 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_10 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_11 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_12 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_13 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_14 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_20 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_21 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_22 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_23 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_24 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_30 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_31 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_32 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_33 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_34 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_40 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_41 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_42 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_43 b h0 h1 hb hba
    | exact finFive_fixedX_compatible_cases_at_44 b h0 h1 hb hba


/-- The six nonidentity candidates are conjugate under the centralizer of
the normalized three-cycle. -/
private theorem finFive_fixedX_second_normalForm_core
    (b : Equiv.Perm (Fin 5)) (hb : b ^ 2 = 1)
    (hba : (b * indexFiveX⁻¹) ^ 3 = 1) (hbne : b ≠ 1) :
    ∃ e : Equiv.Perm (Fin 5),
      e.permCongr indexFiveX = indexFiveX ∧
      e.permCongr b = indexFiveY := by
  rcases finFive_fixedX_compatible_cases b hb hba with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hbne rfl).elim
  · refine ⟨1, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> decide
  · refine ⟨indexFiveX ^ 2, ?_, ?_⟩ <;>
      ext i <;> fin_cases i <;> decide
  · refine ⟨indexFiveX, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> decide
  · refine ⟨Equiv.swap 0 1, ?_, ?_⟩ <;>
      ext i <;> fin_cases i <;> decide
  · refine ⟨Equiv.swap 0 1 * indexFiveX ^ 2, ?_, ?_⟩ <;>
      ext i <;> fin_cases i <;> decide
  · refine ⟨Equiv.swap 0 1 * indexFiveX, ?_, ?_⟩ <;>
      ext i <;> fin_cases i <;> decide

/-- Every compatible candidate fixes one of the two points fixed by the
normalized three-cycle. -/
private theorem finFive_fixedX_second_one_not_transitive_core
    (c : Equiv.Perm (Fin 5)) (hc : c ^ 2 = 1)
    (hca : (c * indexFiveX⁻¹) ^ 3 = 1) :
    ¬ IsTransitiveFinFiveTriple indexFiveX 1 c := by
  rcases finFive_fixedX_compatible_cases c hc hca with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro htrans
    first
    | have ht := htrans 0
      revert ht
      decide
    | have ht := htrans 1
      revert ht
      decide

/-- Among the seven compatible candidates, the last mixed relator and
transitivity leave exactly `indexFiveZ`. -/
private theorem finFive_fixedXY_third_eq_core
    (c : Equiv.Perm (Fin 5))
    (hrel : SatisfiesRelators indexFiveX indexFiveY c)
    (htrans : IsTransitiveFinFiveTriple indexFiveX indexFiveY c) :
    c = indexFiveZ := by
  rcases finFive_fixedX_compatible_cases c hrel.2.2.1
      hrel.2.2.2.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | rfl
    | exfalso
      have hbc0 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 0)
        hrel.2.2.2.2.2
      simpa [pow_succ, indexFiveX, indexFiveY, indexFiveZ,
        indexFiveB03, indexFiveB04, indexFiveB31, indexFiveB41,
        Equiv.swap_apply_def] using hbc0
    | exfalso
      have hbc1 := congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 1)
        hrel.2.2.2.2.2
      simpa [pow_succ, indexFiveX, indexFiveY, indexFiveZ,
        indexFiveB03, indexFiveB04, indexFiveB31, indexFiveB41,
        Equiv.swap_apply_def] using hbc1
    | exfalso
      have ht0 := htrans 0
      revert ht0
      decide
    | exfalso
      have ht1 := htrans 1
      revert ht1
      decide

private theorem finFive_fixedX_second_normalForm_case0 :
    ∀ b : Equiv.Perm (Fin 5), b 0 = 0 → b ^ 2 = 1 →
      (b * indexFiveX⁻¹) ^ 3 = 1 → b ≠ 1 →
      ∃ e : Equiv.Perm (Fin 5),
        e.permCongr indexFiveX = indexFiveX ∧
        e.permCongr b = indexFiveY := by
  intro b _ hb hba hbne
  exact finFive_fixedX_second_normalForm_core b hb hba hbne

private theorem finFive_fixedX_second_normalForm_case1 :
    ∀ b : Equiv.Perm (Fin 5), b 0 = 1 → b ^ 2 = 1 →
      (b * indexFiveX⁻¹) ^ 3 = 1 → b ≠ 1 →
      ∃ e : Equiv.Perm (Fin 5),
        e.permCongr indexFiveX = indexFiveX ∧
        e.permCongr b = indexFiveY := by
  intro b _ hb hba hbne
  exact finFive_fixedX_second_normalForm_core b hb hba hbne

private theorem finFive_fixedX_second_normalForm_case2 :
    ∀ b : Equiv.Perm (Fin 5), b 0 = 2 → b ^ 2 = 1 →
      (b * indexFiveX⁻¹) ^ 3 = 1 → b ≠ 1 →
      ∃ e : Equiv.Perm (Fin 5),
        e.permCongr indexFiveX = indexFiveX ∧
        e.permCongr b = indexFiveY := by
  intro b _ hb hba hbne
  exact finFive_fixedX_second_normalForm_core b hb hba hbne

private theorem finFive_fixedX_second_normalForm_case3 :
    ∀ b : Equiv.Perm (Fin 5), b 0 = 3 → b ^ 2 = 1 →
      (b * indexFiveX⁻¹) ^ 3 = 1 → b ≠ 1 →
      ∃ e : Equiv.Perm (Fin 5),
        e.permCongr indexFiveX = indexFiveX ∧
        e.permCongr b = indexFiveY := by
  intro b _ hb hba hbne
  exact finFive_fixedX_second_normalForm_core b hb hba hbne

private theorem finFive_fixedX_second_normalForm_case4 :
    ∀ b : Equiv.Perm (Fin 5), b 0 = 4 → b ^ 2 = 1 →
      (b * indexFiveX⁻¹) ^ 3 = 1 → b ≠ 1 →
      ∃ e : Equiv.Perm (Fin 5),
        e.permCongr indexFiveX = indexFiveX ∧
        e.permCongr b = indexFiveY := by
  intro b _ hb hba hbne
  exact finFive_fixedX_second_normalForm_core b hb hba hbne

/-- The six nonidentity involutions compatible with the normalized
three-cycle form one orbit under its centralizer. -/
theorem finFive_fixedX_second_normalForm :
    ∀ b : Equiv.Perm (Fin 5), b ^ 2 = 1 →
      (b * indexFiveX⁻¹) ^ 3 = 1 → b ≠ 1 →
      ∃ e : Equiv.Perm (Fin 5),
        e.permCongr indexFiveX = indexFiveX ∧
        e.permCongr b = indexFiveY := by
  intro b hb hba hbne
  exact finFive_fixedX_second_normalForm_core b hb hba hbne

private theorem finFive_fixedX_second_one_not_transitive_case0 :
    ∀ c : Equiv.Perm (Fin 5), c 0 = 0 → c ^ 2 = 1 →
      (c * indexFiveX⁻¹) ^ 3 = 1 →
      ¬ IsTransitiveFinFiveTriple indexFiveX 1 c := by
  intro c _ hc hca
  exact finFive_fixedX_second_one_not_transitive_core c hc hca

private theorem finFive_fixedX_second_one_not_transitive_case1 :
    ∀ c : Equiv.Perm (Fin 5), c 0 = 1 → c ^ 2 = 1 →
      (c * indexFiveX⁻¹) ^ 3 = 1 →
      ¬ IsTransitiveFinFiveTriple indexFiveX 1 c := by
  intro c _ hc hca
  exact finFive_fixedX_second_one_not_transitive_core c hc hca

private theorem finFive_fixedX_second_one_not_transitive_case2 :
    ∀ c : Equiv.Perm (Fin 5), c 0 = 2 → c ^ 2 = 1 →
      (c * indexFiveX⁻¹) ^ 3 = 1 →
      ¬ IsTransitiveFinFiveTriple indexFiveX 1 c := by
  intro c _ hc hca
  exact finFive_fixedX_second_one_not_transitive_core c hc hca

private theorem finFive_fixedX_second_one_not_transitive_case3 :
    ∀ c : Equiv.Perm (Fin 5), c 0 = 3 → c ^ 2 = 1 →
      (c * indexFiveX⁻¹) ^ 3 = 1 →
      ¬ IsTransitiveFinFiveTriple indexFiveX 1 c := by
  intro c _ hc hca
  exact finFive_fixedX_second_one_not_transitive_core c hc hca

private theorem finFive_fixedX_second_one_not_transitive_case4 :
    ∀ c : Equiv.Perm (Fin 5), c 0 = 4 → c ^ 2 = 1 →
      (c * indexFiveX⁻¹) ^ 3 = 1 →
      ¬ IsTransitiveFinFiveTriple indexFiveX 1 c := by
  intro c _ hc hca
  exact finFive_fixedX_second_one_not_transitive_core c hc hca

/-- If the second generator is trivial, no compatible third generator can
make the normalized action transitive. -/
theorem finFive_fixedX_second_one_not_transitive :
    ∀ c : Equiv.Perm (Fin 5), c ^ 2 = 1 →
      (c * indexFiveX⁻¹) ^ 3 = 1 →
      ¬ IsTransitiveFinFiveTriple indexFiveX 1 c := by
  intro c hc hca
  exact finFive_fixedX_second_one_not_transitive_core c hc hca

private theorem finFive_fixedXY_third_eq_case0 :
    ∀ c : Equiv.Perm (Fin 5), c 0 = 0 →
      SatisfiesRelators indexFiveX indexFiveY c →
      IsTransitiveFinFiveTriple indexFiveX indexFiveY c →
      c = indexFiveZ := by
  intro c _ hrel htrans
  exact finFive_fixedXY_third_eq_core c hrel htrans

private theorem finFive_fixedXY_third_eq_case1 :
    ∀ c : Equiv.Perm (Fin 5), c 0 = 1 →
      SatisfiesRelators indexFiveX indexFiveY c →
      IsTransitiveFinFiveTriple indexFiveX indexFiveY c →
      c = indexFiveZ := by
  intro c _ hrel htrans
  exact finFive_fixedXY_third_eq_core c hrel htrans

private theorem finFive_fixedXY_third_eq_case2 :
    ∀ c : Equiv.Perm (Fin 5), c 0 = 2 →
      SatisfiesRelators indexFiveX indexFiveY c →
      IsTransitiveFinFiveTriple indexFiveX indexFiveY c →
      c = indexFiveZ := by
  intro c _ hrel htrans
  exact finFive_fixedXY_third_eq_core c hrel htrans

private theorem finFive_fixedXY_third_eq_case3 :
    ∀ c : Equiv.Perm (Fin 5), c 0 = 3 →
      SatisfiesRelators indexFiveX indexFiveY c →
      IsTransitiveFinFiveTriple indexFiveX indexFiveY c →
      c = indexFiveZ := by
  intro c _ hrel htrans
  exact finFive_fixedXY_third_eq_core c hrel htrans

private theorem finFive_fixedXY_third_eq_case4 :
    ∀ c : Equiv.Perm (Fin 5), c 0 = 4 →
      SatisfiesRelators indexFiveX indexFiveY c →
      IsTransitiveFinFiveTriple indexFiveX indexFiveY c →
      c = indexFiveZ := by
  intro c _ hrel htrans
  exact finFive_fixedXY_third_eq_core c hrel htrans

/-- After the first two generators are normalized, the third one is
forced exactly. -/
theorem finFive_fixedXY_third_eq :
    ∀ c : Equiv.Perm (Fin 5),
      SatisfiesRelators indexFiveX indexFiveY c →
      IsTransitiveFinFiveTriple indexFiveX indexFiveY c →
      c = indexFiveZ := by
  intro c hrel htrans
  exact finFive_fixedXY_third_eq_core c hrel htrans

theorem satisfiesRelators_permCongr (e : Equiv.Perm (Fin 5))
    {a b c : Equiv.Perm (Fin 5)}
    (h : SatisfiesRelators a b c) :
    SatisfiesRelators (e.permCongr a) (e.permCongr b) (e.permCongr c) := by
  exact AbsoluteProfiniteRigidity.Section7AbelianQuotients.satisfiesRelators_map
    h e.permCongrHom.toMonoidHom

theorem isTransitiveFinFiveTriple_permCongr (e : Equiv.Perm (Fin 5))
    {a b c : Equiv.Perm (Fin 5)}
    (h : IsTransitiveFinFiveTriple a b c) :
    IsTransitiveFinFiveTriple
      (e.permCongr a) (e.permCongr b) (e.permCongr c) := by
  intro i
  rcases h (e.symm i) with ha | hb | hc
  · left
    intro hai
    apply ha
    have := congrArg e.symm hai
    simpa [Equiv.permCongr_apply] using this
  · right; left
    intro hbi
    apply hb
    have := congrArg e.symm hbi
    simpa [Equiv.permCongr_apply] using this
  · right; right
    intro hci
    apply hc
    have := congrArg e.symm hci
    simpa [Equiv.permCongr_apply] using this

/-- Normalize the two involutions after the three-cycle has been fixed. -/
theorem finFive_fixedX_relator_normalForm
    (b c : Equiv.Perm (Fin 5))
    (hrel : SatisfiesRelators indexFiveX b c)
    (htrans : IsTransitiveFinFiveTriple indexFiveX b c) :
    ∃ e : Equiv.Perm (Fin 5),
      e.permCongr indexFiveX = indexFiveX ∧
      e.permCongr b = indexFiveY ∧
      e.permCongr c = indexFiveZ := by
  have hbne : b ≠ 1 := by
    intro hb
    apply finFive_fixedX_second_one_not_transitive c
      hrel.2.2.1 hrel.2.2.2.2.1
    simpa [hb] using htrans
  obtain ⟨e, hex, heb⟩ := finFive_fixedX_second_normalForm b
    hrel.2.1 hrel.2.2.2.1 hbne
  let c' := e.permCongr c
  have hrel' : SatisfiesRelators indexFiveX indexFiveY c' := by
    rw [← hex, ← heb]
    exact satisfiesRelators_permCongr e hrel
  have htrans' : IsTransitiveFinFiveTriple indexFiveX indexFiveY c' := by
    rw [← hex, ← heb]
    exact isTransitiveFinFiveTriple_permCongr e htrans
  have hec : c' = indexFiveZ :=
    finFive_fixedXY_third_eq c' hrel' htrans'
  exact ⟨e, hex, heb, hec⟩

/-- Up to relabelling, there is exactly one transitive degree-five action
of the six-relator presentation. -/
theorem finFive_relator_transitive_normalForm
    (a b c : Equiv.Perm (Fin 5))
    (hrel : SatisfiesRelators a b c)
    (htrans : IsTransitiveFinFiveTriple a b c) :
    ∃ e : Equiv.Perm (Fin 5),
      e.permCongr a = indexFiveX ∧
      e.permCongr b = indexFiveY ∧
      e.permCongr c = indexFiveZ := by
  have ha_ne : a ≠ 1 := by
    intro ha
    have hb : b = 1 := by
      calc
        b = b ^ 3 * (b ^ 2)⁻¹ := by group
        _ = 1 := by
          rw [hrel.2.1]
          have hba := hrel.2.2.2.1
          simpa [ha] using hba
    have hc : c = 1 := by
      calc
        c = c ^ 3 * (c ^ 2)⁻¹ := by group
        _ = 1 := by
          rw [hrel.2.2.1]
          have hca := hrel.2.2.2.2.1
          simpa [ha] using hca
    have := htrans 0
    simp [ha, hb, hc] at this
  obtain ⟨d, hd⟩ := finFive_orderThree_normalForm a hrel.1 ha_ne
  let b' := d.permCongr b
  let c' := d.permCongr c
  have hrel' : SatisfiesRelators indexFiveX b' c' := by
    rw [← hd]
    exact satisfiesRelators_permCongr d hrel
  have htrans' : IsTransitiveFinFiveTriple indexFiveX b' c' := by
    rw [← hd]
    exact isTransitiveFinFiveTriple_permCongr d htrans
  obtain ⟨f, hfx, hfb, hfc⟩ :=
    finFive_fixedX_relator_normalForm b' c' hrel' htrans'
  refine ⟨d.trans f, ?_, ?_, ?_⟩
  · change f.permCongr (d.permCongr a) = indexFiveX
    rw [hd, hfx]
  · change f.permCongr (d.permCongr b) = indexFiveY
    exact hfb
  · change f.permCongr (d.permCongr c) = indexFiveZ
    exact hfc

/-- A Schreier cocycle which is a coboundary on a generating set is a
coboundary on the whole group. -/
theorem schreierCocycle_eq_coboundary_of_generators
    {G : Type u} {X : Type v} {A : Type w}
    [Group G] [MulAction G X] [MulAction.IsPretransitive G X]
    [CommGroup A] (o : X) (S : Set G) (hS : Subgroup.closure S = ⊤)
    (q : MulAction.stabilizer G o →* A) (b : X → A)
    (hgenerator : ∀ g ∈ S, ∀ a : X,
      q (schreierCocycle o g a) = b (g • a) * (b a)⁻¹) :
    ∀ g : G, ∀ a : X,
      q (schreierCocycle o g a) = b (g • a) * (b a)⁻¹ := by
  let P : Subgroup G :=
    { carrier := {g | ∀ a : X,
          q (schreierCocycle o g a) = b (g • a) * (b a)⁻¹}
      one_mem' := by
        intro a
        simp
      mul_mem' := by
        intro g h hg hh a
        rw [schreierCocycle_mul, map_mul, hg, hh, mul_smul]
        group
      inv_mem' := by
        intro g hg a
        rw [schreierCocycle_inv, map_inv, hg]
        rw [smul_inv_smul]
        group }
  have hSP : S ⊆ P := by
    intro g hg
    exact hgenerator g hg
  have hP : P = ⊤ := by
    apply top_unique
    rw [← hS, Subgroup.closure_le]
    exact hSP
  intro g a
  have hg : g ∈ P := by rw [hP]; exact Subgroup.mem_top g
  exact hg a

/-- The finite linear algebra behind the index-five calculation.  Written
multiplicatively, it is Gaussian elimination over `F₂`: the relator
equations force every cocycle on the canonical action to be a coboundary. -/
theorem indexFive_cocycle_is_coboundary
    {A : Type u} [CommGroup A]
    (hsq : ∀ a : A, a ^ 2 = 1)
    (X Y Z : Fin 5 → A)
    (hX0 : X 0 * X 0 * X 0 = 1)
    (hX1 : X 1 * X 1 * X 1 = 1)
    (hX234 : X 4 * X 3 * X 2 = 1)
    (hY12 : Y 2 * Y 1 = 1)
    (hY34 : Y 4 * Y 3 = 1)
    (hYX0 : Y 0 * X 0 * Y 0 * X 0 * Y 0 * X 0 = 1)
    (hYX1 : Y 2 * X 2 * Y 4 * X 4 * Y 1 * X 1 = 1)
    (hZ02 : Z 2 * Z 0 = 1)
    (hZ34 : Z 4 * Z 3 = 1)
    (hZX1 : Z 1 * X 1 * Z 1 * X 1 * Z 1 * X 1 = 1)
    (hZX0 : Z 2 * X 2 * Z 4 * X 4 * Z 0 * X 0 = 1) :
    ∃ b : Fin 5 → A,
      (∀ i, X i = b (indexFiveX i) * (b i)⁻¹) ∧
      (∀ i, Y i = b (indexFiveY i) * (b i)⁻¹) ∧
      (∀ i, Z i = b (indexFiveZ i) * (b i)⁻¹) := by
  have hinv (a : A) : a⁻¹ = a := by
    have ha : a * a = 1 := by simpa only [pow_two] using hsq a
    exact (eq_inv_of_mul_eq_one_left ha).symm
  have hpair (a b : A) (h : a * b = 1) : a = b := by
    exact (eq_inv_of_mul_eq_one_left h).trans (hinv b)
  have htriple (a b c : A) (h : a * b * c = 1) : a = b * c := by
    calc
      a = (a * b * c) * (b * c) := by
        have hbc : (b * c) * (b * c) = 1 := by
          simpa only [pow_two] using hsq (b * c)
        calc
          a = a * 1 := by simp
          _ = a * ((b * c) * (b * c)) := by rw [hbc]
          _ = (a * b * c) * (b * c) := by ac_rfl
      _ = b * c := by rw [h]; simp
  have hodd (a : A) (h : a * a * a = 1) : a = 1 := by
    calc
      a = a * a := htriple a a a h
      _ = 1 := by simpa only [pow_two] using hsq a
  have hmulSelf (a : A) : a * a = 1 := by
    simpa only [pow_two] using hsq a
  have hcancel (a b : A) : a * b * a = b := by
    calc
      a * b * a = (a * a) * b := by ac_rfl
      _ = b := by rw [hmulSelf]; simp
  have hfour (a b : A) : a * b * a * b = 1 := by
    calc
      a * b * a * b = (a * a) * (b * b) := by ac_rfl
      _ = 1 := by rw [hmulSelf, hmulSelf]; simp
  have hfive (a b c : A) : a * b * c * a * b = c := by
    calc
      a * b * c * a * b = (a * a) * (b * b) * c := by ac_rfl
      _ = c := by rw [hmulSelf, hmulSelf]; simp
  have hprefix (a b c : A) : a * (a * b * c) = b * c := by
    calc
      a * (a * b * c) = (a * a) * (b * c) := by ac_rfl
      _ = b * c := by rw [hmulSelf]; simp
  have hX0' : X 0 = 1 := hodd (X 0) hX0
  have hX1' : X 1 = 1 := hodd (X 1) hX1
  have hX4' : X 4 = X 2 * X 3 := htriple (X 4) (X 3) (X 2) hX234 |>.trans (mul_comm _ _)
  have hY1' : Y 1 = Y 2 := hpair (Y 2) (Y 1) hY12 |>.symm
  have hY3' : Y 3 = Y 4 := hpair (Y 4) (Y 3) hY34 |>.symm
  have hY0cube : Y 0 * Y 0 * Y 0 = 1 := by
    simpa only [hX0', mul_one] using hYX0
  have hY0' : Y 0 = 1 := hodd (Y 0) hY0cube
  have hYX1' : X 2 * Y 4 * X 4 = 1 := by
    calc
      X 2 * Y 4 * X 4 =
          Y 2 * X 2 * Y 4 * X 4 * Y 2 := by
            have hY2 : Y 2 * Y 2 = 1 := by
              simpa only [pow_two] using hsq (Y 2)
            calc
              X 2 * Y 4 * X 4 = 1 * (X 2 * Y 4 * X 4) := by simp
              _ = (Y 2 * Y 2) * (X 2 * Y 4 * X 4) := by rw [hY2]
              _ = Y 2 * X 2 * Y 4 * X 4 * Y 2 := by ac_rfl
      _ = Y 2 * X 2 * Y 4 * X 4 * Y 1 * X 1 := by
            rw [hY1', hX1']
            simp
      _ = 1 := hYX1
  have hY4pre : Y 4 = X 2 * X 4 := by
    apply htriple
    calc
      Y 4 * X 2 * X 4 = X 2 * Y 4 * X 4 := by ac_rfl
      _ = 1 := hYX1'
  have hY4' : Y 4 = X 3 := by
    calc
      Y 4 = X 2 * X 4 := hY4pre
      _ = X 2 * (X 2 * X 3) := by rw [hX4']
      _ = (X 2 * X 2) * X 3 := by group
      _ = X 3 := by rw [show X 2 * X 2 = 1 by
        simpa only [pow_two] using hsq (X 2)]; simp
  have hY3'' : Y 3 = X 3 := hY3'.trans hY4'
  have hZ2' : Z 2 = Z 0 := hpair (Z 2) (Z 0) hZ02
  have hZ3' : Z 3 = Z 4 := hpair (Z 4) (Z 3) hZ34 |>.symm
  have hZ1cube : Z 1 * Z 1 * Z 1 = 1 := by
    simpa only [hX1', mul_one] using hZX1
  have hZ1' : Z 1 = 1 := hodd (Z 1) hZ1cube
  have hZX0' : X 2 * Z 4 * X 4 = 1 := by
    calc
      X 2 * Z 4 * X 4 =
          Z 0 * X 2 * Z 4 * X 4 * Z 0 := by
            have hZ0 : Z 0 * Z 0 = 1 := by
              simpa only [pow_two] using hsq (Z 0)
            calc
              X 2 * Z 4 * X 4 = 1 * (X 2 * Z 4 * X 4) := by simp
              _ = (Z 0 * Z 0) * (X 2 * Z 4 * X 4) := by rw [hZ0]
              _ = Z 0 * X 2 * Z 4 * X 4 * Z 0 := by ac_rfl
      _ = Z 2 * X 2 * Z 4 * X 4 * Z 0 * X 0 := by
            rw [hZ2', hX0']
            simp
      _ = 1 := hZX0
  have hZ4pre : Z 4 = X 2 * X 4 := by
    apply htriple
    calc
      Z 4 * X 2 * X 4 = X 2 * Z 4 * X 4 := by ac_rfl
      _ = 1 := hZX0'
  have hZ4' : Z 4 = X 3 := by
    calc
      Z 4 = X 2 * X 4 := hZ4pre
      _ = X 2 * (X 2 * X 3) := by rw [hX4']
      _ = (X 2 * X 2) * X 3 := by group
      _ = X 3 := by rw [show X 2 * X 2 = 1 by
        simpa only [pow_two] using hsq (X 2)]; simp
  have hZ3'' : Z 3 = X 3 := hZ3'.trans hZ4'
  let b : Fin 5 → A := ![1, Z 0 * Y 2, Z 0,
    Z 0 * X 2, Z 0 * X 2 * X 3]
  refine ⟨b, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp [b, indexFiveX, Equiv.swap_apply_def, hX0']
    · simp [b, indexFiveX, Equiv.swap_apply_def, hX1']
    · simp [b, indexFiveX, Equiv.swap_apply_def, hinv]
      convert (hcancel (Z 0) (X 2)).symm using 1 <;> ac_rfl
    · simp [b, indexFiveX, Equiv.swap_apply_def, hinv]
      convert (hfive (Z 0) (X 2) (X 3)).symm using 1 <;> ac_rfl
    · simp [b, indexFiveX, Equiv.swap_apply_def, hX4', hinv]
      exact (hprefix (Z 0) (X 2) (X 3)).symm
  · intro i
    fin_cases i
    · simp [b, indexFiveY, Equiv.swap_apply_def, hY0']
    · simp [b, indexFiveY, Equiv.swap_apply_def, hY1', hinv]
      convert (hcancel (Z 0) (Y 2)).symm using 1 <;> ac_rfl
    · simp [b, indexFiveY, Equiv.swap_apply_def, hinv]
      convert (hcancel (Z 0) (Y 2)).symm using 1 <;> ac_rfl
    · simp [b, indexFiveY, Equiv.swap_apply_def, hY3'', hinv]
      convert (hfive (Z 0) (X 2) (X 3)).symm using 1 <;> ac_rfl
    · simp [b, indexFiveY, Equiv.swap_apply_def, hY4', hinv]
      convert (hfive (Z 0) (X 2) (X 3)).symm using 1 <;> ac_rfl
  · intro i
    fin_cases i
    · simp [b, indexFiveZ, Equiv.swap_apply_def, hinv]
    · simp [b, indexFiveZ, Equiv.swap_apply_def, hZ1', hinv]
      convert (hfour (Z 0) (Y 2)).symm using 1 <;> ac_rfl
    · simp [b, indexFiveZ, Equiv.swap_apply_def, hZ2', hinv]
    · simp [b, indexFiveZ, Equiv.swap_apply_def, hZ3'', hinv]
      convert (hfive (Z 0) (X 2) (X 3)).symm using 1 <;> ac_rfl
    · simp [b, indexFiveZ, Equiv.swap_apply_def, hZ4', hinv]
      convert (hfive (Z 0) (X 2) (X 3)).symm using 1 <;> ac_rfl

end

end Submission.Section7IndexFive
