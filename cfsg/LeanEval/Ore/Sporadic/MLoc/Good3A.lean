module

public import LeanEval.Ore.Sporadic.MLoc.Defs
public import CFSG.Monster.Existence.InvolutionClasses

/-!
# The 3A-rooted part of the good-root step of `H_Cgen`

`H_Cgen_of` (`MLoc/CgenDerive`) applies its good-root hypothesis only to elements `g` of
`C(2A) = C(tGmat)` with no conjugate in `Hmat = C(2B)`.  For roots in 3C, 5A, 7A, 11A the local
results (`M_local_3C`, …) apply; for a 3A root only `Good3A` below is needed — a statement much
weaker than Ore for all of `C(3A) = 3.Fi24′`.

CTblLib facts behind it (GAP 4.14 + CTblLib, `BLUEPRINT-Good3A.md`): an `M`-class meeting `2.B`, not
meeting `2^{1+24}.Co1`, with a 3A power and no 3C/5A/7A/11A power is 39a or 78a.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated

/-- some non-trivial power of `g` is conjugate to `t3C`, `t5A`, `t7A` or `t11`
(a good root other than 3A) -/
@[expose] def OtherGoodRoot (g : Gmat) : Prop :=
  ∃ t ∈ Subgroup.zpowers g, t ≠ 1 ∧
    (IsConj t3C t ∨ IsConj t5A t ∨ IsConj t7A t ∨ IsConj t11 t)

/-- **Good3A.** An element of `C(2A)` with no `Hmat`-conjugate, with a 3A power and no other good
root, is a commutator in `M`.  (By CTblLib such `g` lies in class 39a or 78a.) -/
@[expose] def Good3A : Prop :=
  ∀ g ∈ Subgroup.centralizer ({CFSG.Monster.Existence.tGmat} : Set Gmat),
    (∀ c : Gmat, c * g * c⁻¹ ∉ HmatG) →
    (∃ t ∈ Subgroup.zpowers g, t ≠ 1 ∧ IsConj t3A t) → ¬ OtherGoodRoot g →
      g ∈ commutatorSet Gmat

/-- a good root is a 3A root or another good root -/
theorem goodRoot_cases {g : Gmat} (h : GoodRoot g) :
    (∃ t ∈ Subgroup.zpowers g, t ≠ 1 ∧ IsConj t3A t) ∨ OtherGoodRoot g := by
  obtain ⟨t, ht, h1, h | h⟩ := h
  · exact Or.inl ⟨t, ht, h1, h⟩
  · exact Or.inr ⟨t, ht, h1, h⟩

end CFSG.LeanEval.Ore.M
