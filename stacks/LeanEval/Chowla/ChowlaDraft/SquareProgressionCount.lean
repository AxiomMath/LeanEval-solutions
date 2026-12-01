module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.SquareProgressionBalls
public import LeanEval.Chowla.ChowlaDraft.SquareRootBallCount

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Counting square values in a progression

The set `squareValueProgression d M A a` of square values in a progression and explicit bounds on its cardinality, first for a fixed multiplier and then uniformly, with dependence on the modulus only through its divisor count.
-/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial ChowlaAndTwinPrimeOverFqT

variable {F : Type*} [Field F] [Finite F]

/-- The square-value progression bound for one fixed nonzero multiplier.
The shift a is arbitrary, and M and A may have repeated prime factors. -/
theorem card_fixed_square_progression_le (d : ℕ) {M A : F[X]}
    (hM : M.Monic) (hA : A ≠ 0) (a : F[X]) :
    Nat.card {g : F[X] // g.degree < d ∧ ∃ B : F[X], a+g*M=A*B^2} ≤
      2 * Nat.card (monicDivisors M) * Nat.card F^((d+1)/2) := by
  classical
  let G := {g : F[X] // g.degree < d ∧ ∃ B : F[X], a+g*M=A*B^2}
  by_cases hG : Nonempty G
  · obtain ⟨g₀⟩ := hG
    obtain ⟨B₀, hB₀⟩ := g₀.prop.2
    let N : F[X] := M / gcd M A
    have hN : N.Monic := monic_div_gcd hM
    let K : ℕ := (M.natDegree+d-A.natDegree+1)/2
    let Splus : Set F[X] := {B | (B-B₀).degree< K ∧ N∣B^2-B₀^2}
    let Sminus : Set F[X] := {B | (B-(-B₀)).degree< K ∧ N∣B^2-B₀^2}
    have hfinPlus : Splus.Finite := (finite_degree_ball K B₀).subset (fun _ h => h.1)
    have hfinMinus : Sminus.Finite := (finite_degree_ball K (-B₀)).subset (fun _ h => h.1)
    let U := Splus ∪ Sminus
    let : Finite U := (hfinPlus.union hfinMinus).to_subtype
    have hmem (g : G) : Classical.choose g.prop.2 ∈ U := by
      have hs := square_progression_two_balls hM.ne_zero hA g.prop.1 g₀.prop.1
        (Classical.choose_spec g.prop.2) hB₀
      have hc : N ∣ (Classical.choose g.prop.2)^2-B₀^2 :=
        div_gcd_dvd_of_dvd_mul hM.ne_zero hs.1
      rcases hs.2 with hm | hp
      · exact Or.inl ⟨hm, hc⟩
      · exact Or.inr ⟨by simpa only [sub_neg_eq_add] using hp, hc⟩
    let φ : G → U := fun g => ⟨Classical.choose g.prop.2, hmem g⟩
    have hinj : Function.Injective φ := by
      intro g h he
      have heB : Classical.choose g.prop.2 = Classical.choose h.prop.2 :=
        congrArg Subtype.val he
      have heq : a+(g : F[X])*M = a+(h : F[X])*M := by
        rw [Classical.choose_spec g.prop.2, Classical.choose_spec h.prop.2, heB]
      exact Subtype.ext (mul_right_cancel₀ hM.ne_zero (add_left_cancel heq))
    have htau : Nat.card (monicDivisors N) ≤ Nat.card (monicDivisors M) := by
      let : Finite (monicDivisors M) := (finite_monicDivisors hM.ne_zero).to_subtype
      have hNM : N ∣ M := EuclideanDomain.div_dvd_of_dvd (gcd_dvd_left M A)
      apply Nat.card_le_card_of_injective
        (fun D : monicDivisors N => (⟨D.val, D.prop.1, D.prop.2.trans hNM⟩ : monicDivisors M))
      intro D E he
      exact Subtype.ext (congrArg (fun D : monicDivisors M => (D : F[X])) he)
    have hexp : K-(N.natDegree+1)/2 ≤ (d+1)/2 := by
      have hn := natDegree_sub_le_natDegree_div_gcd hM.ne_zero hA
      dsimp [K, N]
      omega
    have hv : Nat.card F^(K-(N.natDegree+1)/2) ≤ Nat.card F^((d+1)/2) :=
      Nat.pow_le_pow_right Nat.card_pos hexp
    have hplus : Splus.ncard ≤ Nat.card (monicDivisors N)*Nat.card F^(K-(N.natDegree+1)/2) :=
      card_squareRoot_ball_le hN B₀ B₀ K
    have hminus : Sminus.ncard ≤ Nat.card (monicDivisors N)*Nat.card F^(K-(N.natDegree+1)/2) :=
      card_squareRoot_ball_le hN B₀ (-B₀) K
    calc
      Nat.card G ≤ Nat.card U := Nat.card_le_card_of_injective φ hinj
      _ = (Splus ∪ Sminus).ncard := Nat.card_coe_set_eq _
      _ ≤ Splus.ncard+Sminus.ncard := Set.ncard_union_le _ _
      _ ≤ 2*(Nat.card (monicDivisors N)*Nat.card F^(K-(N.natDegree+1)/2)) := by omega
      _ ≤ 2*(Nat.card (monicDivisors M)*Nat.card F^((d+1)/2)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul htau hv)
      _ = _ := by ring
  · have : IsEmpty G := not_nonempty_iff.mp hG
    change Nat.card G ≤ _
    simp

/-- The square-value progression set in Proposition 4.2, including zero scalars. -/
def squareValueProgression (d : ℕ) (M A a : F[X]) : Set F[X] :=
  {g | g.degree < d ∧ ∃ c : F, ∃ B : F[X], a+g*M=Polynomial.C c*A*B^2}

/-- An explicit characteristic-free bound for square values in a polynomial
progression; all dependence on the modulus is through its divisor count. -/
theorem card_square_value_progression_le (d : ℕ) {M A : F[X]}
    (hM : M.Monic) (hA : A ≠ 0) (a : F[X]) :
    (squareValueProgression d M A a).ncard ≤
      1+2*(Nat.card F-1)*Nat.card (monicDivisors M)*Nat.card F^((d+1)/2) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  let S : F → Set F[X] := fun c =>
    {g | g.degree< d ∧ ∃ B : F[X], a+g*M=(Polynomial.C c*A)*B^2}
  have hfinite (c : F) : (S c).Finite := by
    apply (finite_degree_ball d (0 : F[X])).subset
    intro g hg
    change (g-0).degree< d
    simpa only [sub_zero] using hg.1
  have heq : squareValueProgression d M A a = ⋃ c : F, S c := by
    ext g
    simp only [squareValueProgression, Set.mem_ofPred_eq, Set.mem_iUnion, S]
    constructor
    · rintro ⟨hd, c, B, hB⟩
      exact ⟨c, hd, B, hB⟩
    · rintro ⟨c, hd, B, hB⟩
      exact ⟨hd, c, B, hB⟩
  have hzero : (S 0).ncard ≤ 1 := by
    apply (Set.ncard_le_one (hfinite 0)).mpr
    intro g hg h hh
    obtain ⟨B, hB⟩ := hg.2
    obtain ⟨C, hC⟩ := hh.2
    simp only [Polynomial.C_0, zero_mul] at hB hC
    exact mul_right_cancel₀ hM.ne_zero (add_left_cancel (hB.trans hC.symm))
  have hnz (c : F) (hc : c ≠ 0) : (S c).ncard ≤
      2*Nat.card (monicDivisors M)*Nat.card F^((d+1)/2) := by
    exact card_fixed_square_progression_le d hM
      (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hA) a
  have hcard : Fintype.card {c : F // c ≠ 0} = Nat.card F-1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Nat.card_eq_fintype_card]
  rw [heq]
  calc
    _ ≤ ∑ c : F, (S c).ncard := Set.ncard_iUnion_le_of_fintype S
    _ = (S 0).ncard+∑ c : {c : F // c ≠ 0}, (S c).ncard :=
      Fintype.sum_eq_add_sum_subtype_ne (fun c => (S c).ncard) 0
    _ ≤ 1+∑ _c : {c : F // c ≠ 0},
        2*Nat.card (monicDivisors M)*Nat.card F^((d+1)/2) :=
      Nat.add_le_add hzero (Finset.sum_le_sum (fun c _ => hnz c c.prop))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard]; ring

end ChowlaAndTwinPrimeOverFqT
