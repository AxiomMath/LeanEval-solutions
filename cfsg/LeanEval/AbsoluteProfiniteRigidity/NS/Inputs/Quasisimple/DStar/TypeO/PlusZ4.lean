module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeO.PlusSL4
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeO.Plus
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeA.WitnessCore

/-!
# `δ*`, type D, `n` odd, `-1` a square: a commutator acting as `-I_V` (node `qs-dstar-typeO-z4`)
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeO

open CFSG.Assembly.LowTwoRank CFSG.LieType.Universal.Spin CFSG.ClassicalGroups.Orthogonal
  CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed CliffordAlgebra
open scoped commutatorElement

variable {K : Type} [Field K] {n : ℕ} (hn : 3 ≤ n)

theorem commute_H6_pairSL2 {g : spinGroup (quadPlus n K)} (hg : g ∈ H6 (plusFrame n K hn) hn)
    (M : Matrix.SpecialLinearGroup (Fin 2) K) (l : ℕ) :
    Commute g (pairSL2 K hn 3 M l) := by
  unfold pairSL2
  split_ifs with h
  · exact commute_H6_longSL2 hg _ (by simp <;> omega) (by simp <;> omega) _ _ _
  · exact Commute.one_right _

theorem commute_H6_xProd {g : spinGroup (quadPlus n K)} (hg : g ∈ H6 (plusFrame n K hn) hn)
    (M : Matrix.SpecialLinearGroup (Fin 2) K) (m : ℕ) : Commute g (xProd K hn 3 M m) := by
  induction m with
  | zero => exact Commute.one_right _
  | succ m ih => exact ih.mul_right (commute_H6_pairSL2 hn hg M m)

theorem exists_z4_commutator [Finite K] (ho : Odd n) (h2 : (2 : K) ≠ 0) (hsq : IsSquare (-1 : K)) :
    ∃ X Y : spinGroup (quadPlus n K), ActsBy (plusFrame n K hn) ⁅X, Y⁆ (fun _ => -1) := by
  obtain ⟨ι, hι'⟩ := hsq
  have hι : ι ^ 2 = -1 := by rw [sq, ← hι']
  have hprim : IsPrimitiveRoot ι 4 := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h1 : ι ^ (2 ^ 1) ≠ 1 := by
      rw [pow_one, hι]
      intro h
      apply h2
      linear_combination -h
    have h4 : ι ^ (2 ^ (1 + 1)) = 1 := by
      rw [show 2 ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, hι]; norm_num
    have := orderOf_eq_prime_pow h1 h4
    rw [show 2 ^ (1 + 1) = 4 by norm_num] at this
    rw [← this]
    exact IsPrimitiveRoot.orderOf ι
  haveI : NeZero (4 : ℕ) := ⟨by norm_num⟩
  obtain ⟨A, B, hA, hB, hBA⟩ := TypeA.heis_pair (d := 4) ι hprim
  obtain ⟨x6, hx6, y6, hy6, hR⟩ := exists_commutator_z6 (F := plusFrame n K hn) (hn := hn) A B hA hB
    ι hι hBA
  obtain ⟨Mi, Mj, hc⟩ := exists_q8_sl2 h2
  obtain ⟨k, hk⟩ := ho
  have hm : 3 + 2 * ((n - 3) / 2) = n := by omega
  set m := (n - 3) / 2 with hmdef
  refine ⟨x6 * xProd K hn 3 Mi m, y6 * xProd K hn 3 Mj m, ?_⟩
  rw [commutator_mul_mul (commute_H6_xProd hn hx6 Mi m) (commute_H6_xProd hn hx6 Mj m)
    (commute_H6_xProd hn hy6 Mi m) (commute_H6_xProd hn hy6 Mj m), commutator_xProd hn 3 Mi Mj hc m]
  have hP := actsBy_pairProd (K := K) hn 3 (m := m) (by omega)
  intro p r
  rw [map_mul, LinearEquiv.mul_apply, hP p r]
  simp only [map_smul]
  by_cases hp : p.val < 3
  · rw [if_neg (by omega), one_smul]
    have : (plusFrame n K hn).vec p r = uvec (plusFrame n K hn) hn (fr ⟨p.val, hp⟩ r) := by
      rw [uvec_fr, show kk hn ⟨p.val, hp⟩ = p from Fin.ext rfl]
    rw [this, hR.1]
    simp [Matrix.one_apply]
  · rw [if_pos ⟨by omega, by omega⟩, hR.2 p (by omega) r]

end NikolovSegal.Quasisimple.DStar.TypeO
