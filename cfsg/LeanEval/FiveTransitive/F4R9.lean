module

public import LeanEval.FiveTransitive.F4R8
public import LeanEval.FiveTransitive.F4C
public import LeanEval.FiveTransitive.AbelPair
public import LeanEval.FiveTransitive.FieldDual

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.F4Ree

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
open CFSG.LieType.Ree CFSG.LieType.Ree.ReeTag CFSG.LieType.Ree.LargeReeCover
open CFSG.Applications.LeanEval.FiveTransitive.F4C (rp rp_root_pos rp_injOn)

variable {K : Type} [Field K] [CharP K 2] {a : ℕ} [Finite K]

theorem Zr_ne_one {u : K} (hu : u ≠ 0) : Zr (a := a) u ≠ 1 := by
  intro h
  have hr44 := rp_root_pos (by norm_num : 24 ≤ 44) (by norm_num : 44 ≤ 47)
  have hr47 := rp_root_pos (by norm_num : 24 ≤ 47) (by norm_num : 47 ≤ 47)
  have hne : rp 44 ≠ rp 47 := fun h' => by
    have := rp_injOn (by norm_num) (by norm_num) (by norm_num) (by norm_num) h'
    omega
  have key := pinnedX_list_prod_injective (τ := Tag.F4) (R := K) [rp 44, rp 47]
    (by simp [hne]) (by simp [hr44, hr47])
    (fun α => if α = rp 44 then u else sg a u) (fun _ => 0) (by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        pinnedX_zero, if_true, if_neg hne.symm]
      exact h)
  have := key (rp 44) (by simp)
  exact hu (by simpa using this)

end CFSG.Applications.LeanEval.FiveTransitive.F4Ree
