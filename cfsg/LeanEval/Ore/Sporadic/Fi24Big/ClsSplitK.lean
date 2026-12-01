module

public import LeanEval.Ore.Sporadic.Fi24Big.ClsSplit

/-!
# Fi24' search: node splitting with explicit surviving children

`sub_succ_zero_kids`: the subtree of a node vanishes if every candidate child is either pruned by
`condK` or listed in `kids`, and the subtree of each listed child vanishes.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

theorem sub_succ_zero_kids (c : Cfg 306936 6 (List PA)) (r i : ℕ) (x : List PA)
    (kids : List (List PA)) (hk : ∀ t ∈ kids, c.sub r (i + 1) (c.E.mc x t) = 0)
    (h : (c.Ts i x).all (fun t => !c.condK i x t || kids.contains t) = true) :
    c.sub (r + 1) i x = 0 := by
  refine sub_succ_zero c r i x fun t ht => ?_
  have := List.all_eq_true.1 h t ht
  unfold okQ
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this ⊢
  rcases this with h1 | h1
  · simp [h1]
  · simp [hk t (List.contains_iff_mem.1 h1)]

end CFSG.LeanEval.Ore.Fi24S
