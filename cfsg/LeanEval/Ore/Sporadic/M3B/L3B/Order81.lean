module

public import LeanEval.Ore.Sporadic.M3B.L3B.Exp9
public import LeanEval.Ore.Sporadic.M3B.L3B.QExp

/-!
# L3B piece 3b: 3-elements of `H0` have order dividing `27`

`h81_of`: with `ker ρ = Q` (P11) and `|ρ(H0)|₃ = 3^7`, every 3-element `y` of `H0` has
`ρ(y)^9 = 1` (`three_elem_pow9`), so `y^9 ∈ Q`, so `y^27 = 1` (`QQ_pow3`).
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned

/-- No 3-element of `H0` has order divisible by `81`: the kernel `Q` has exponent `3` and `ρ(H0)`
has 3-part `3^7` with exponent dividing `9`. -/
theorem h81_of (hker : rhoH0.ker = QQ.subgroupOf H0)
    (hcard3 : (Nat.card rhoH0.range).factorization 3 = 7) :
    ∀ y ∈ H0, (∃ a : ℕ, orderOf y = 3 ^ a) → ¬ 81 ∣ orderOf y := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  intro y hy ⟨a, ha⟩ h81
  set yH : H0 := ⟨y, hy⟩ with hyH
  have hyo : orderOf yH = 3 ^ a := by rw [hyH, Subgroup.orderOf_mk]; exact ha
  have hgens := gen_mem_range
  have hA : (rhoH0 yH : GL (Fin 12) (ZMod 3)) ∈ rhoH0.range := ⟨yH, rfl⟩
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
    (hyo ▸ orderOf_map_dvd rhoH0 yH)
  have h9 := N3.three_elem_pow9 rhoH0.range (hgens _ (by simp)) (hgens _ (by simp))
    (hgens _ (by simp)) hcard3 _ hA k hk
  have hker9 : yH ^ 9 ∈ rhoH0.ker := by
    rw [MonoidHom.mem_ker, map_pow]; exact h9
  rw [hker] at hker9
  have hq : y ^ 9 ∈ QQ := Subgroup.mem_subgroupOf.mp hker9
  have h27 : y ^ 27 = 1 := by
    have := QQ_pow3 _ hq
    rw [← pow_mul] at this
    exact this
  have hd : orderOf y ∣ 27 := orderOf_dvd_of_pow_eq_one h27
  have := Nat.le_of_dvd (by norm_num) (h81.trans hd)
  omega

end CFSG.LeanEval.Ore.M3B
