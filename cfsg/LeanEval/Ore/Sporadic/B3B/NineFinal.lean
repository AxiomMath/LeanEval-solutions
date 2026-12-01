module

public import LeanEval.Ore.Sporadic.B3B.NineMain
public import LeanEval.Ore.Sporadic.B3B.NineSyl3
public import LeanEval.Ore.Sporadic.B3B.NineSyl2Inst
public import LeanEval.Ore.Sporadic.B3B.NineCls0
public import LeanEval.Ore.Sporadic.B3B.NineCls1
public import LeanEval.Ore.Sporadic.B3B.NineCls2
public import LeanEval.Ore.Sporadic.B3B.NineCls3

/-!
# 9-layer: the final theorem `nine_layer`

For `X` in `Mod = V ⋊ S` of order `3k` (`k > 1` prime to `3`) with `3`-part `X ^ e`
(`e ≡ 1 (mod 3)`, `k ∣ e`): `X` commutes with a conjugate of `j0`, or `kappa (X ^ e) = 0`, or `X` or `X⁻¹`
is conjugate to one of the four witnesses `W18p, W18m, W36p, W36m` (`Wset`).
-/

public section

namespace CFSG.LeanEval.Ore.B3B

/-- the finite data of the 9-layer, given `|S| = 3317760` -/
@[expose] def nineData (hS : Nat.card S = 3317760) : NineData Wset where
  s := fun i => repsSn i.val
  Q := fun i => match i with
    | 0 => (Subgroup.closure {g : S | ∃ p ∈ gpQ0, p.2 = g} : Set S)
    | 1 => (Subgroup.closure {g : S | ∃ p ∈ gpQ0, p.2 = g} : Set S)
    | 2 => (Subgroup.closure {g : S | ∃ p ∈ gpQ2, p.2 = g} : Set S)
    | 3 => (Subgroup.closure {g : S | ∃ p ∈ gpQ3, p.2 = g} : Set S)
  syl3 := syl3 hS
  syl2 := by
    intro i B _ hcomm hcop
    fin_cases i
    · exact syl2_rep0 hS B hcomm hcop
    · exact syl2_rep1 hS B hcomm hcop
    · exact syl2_rep2 hS B hcomm hcop
    · exact syl2_rep3 hS B hcomm hcop
  nf := by
    intro i B hB hB1 _ u hBu hNu
    fin_cases i
    · exact nf_class0 B hB hB1 u hBu hNu
    · exact nf_class1 B hB hB1 u hBu hNu
    · exact nf_class2 B hB hB1 u hBu hNu
    · exact nf_class3 B hB hB1 u hBu hNu

/-- **the 9-layer** -/
theorem nine_layer (hS : Nat.card S = 3317760) (X : Mod) (k e : ℕ) (hk : orderOf X = 3 * k)
    (hk3 : k.Coprime 3) (hk1 : 1 < k) (he3 : e % 3 = 1) (hek : k ∣ e) :
    Covered X ∨ kappa (X ^ e) = 0 ∨ (∃ m : Mod, m * X * m⁻¹ ∈ Wset) ∨ (∃ m : Mod, m * X⁻¹ * m⁻¹ ∈ Wset) :=
  nine_layer_abs (nineData hS) X k e hk hk3 hk1 he3 hek

end CFSG.LeanEval.Ore.B3B
