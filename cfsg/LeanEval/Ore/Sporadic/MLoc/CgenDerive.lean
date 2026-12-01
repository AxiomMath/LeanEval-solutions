module

public import LeanEval.Ore.Sporadic.MLoc.CgenRows
public import LeanEval.Ore.Sporadic.MLoc.CgenLift
public import LeanEval.Ore.Sporadic.MLoc.CgenFree
public import LeanEval.Ore.Sporadic.Local.Cover

/-!
# `H_Cgen′` and `H_Cgen` from the pieces

`H_Cgen'_of` : the lifting-defect statement of `MLoc/Inputs` (exact form), from
* `H_Cgen_11` (`NonReal`, `Cover25`, in `CgenRows`),
* the free rows (`CgenFree`: 13, 17, 19, 31, 47),
* the named hypotheses `CgenClassif` (a CTblLib fact about `M`), `H_Cgen_27`, `H_Cgen_54` (M-3B).

`H_Cgen_of` : `H_Cgen` from `H'` via `L_Blift` (Ore(B) as hypothesis), `M_hmat`, and the
good-root rows of `Cgen`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Open CFSG.Blueprint

/-- Order classification (CTblLib): an element of `Cgen` with no `Hmat`-conjugate, no good root and
not conjugate to `g * tStar` has one of these orders.

Not provable from the B element orders (it needs the class fusion of `2.B` into `M`). Verified offline
with GAP/CTblLib: `numerics/m3b/cgen*.g`, `tasks/spor-M-3B-research.md` §7.3 (branch s-M-3Bres).
Exactly 20 M-classes qualify: free (13a, 17a, 19a, 31a, 31b, 47a, 47b), via M-3B (27a, 54a), and the 11
non-trivial ones (25a, 26a, 34a, 38a, 50a, 62a, 62b, 94a, 94b, 104a, 104b). -/
@[expose] def CgenClassif : Prop :=
  ∀ g ∈ Subgroup.centralizer ({tGmat} : Set Gmat), NoHmatConj g → ¬ GoodRoot g →
    ¬ IsConj g (g * tGmat) →
    orderOf g ∈ ({13, 17, 19, 25, 26, 27, 31, 34, 38, 47, 50, 54, 62, 94, 104} : Finset ℕ)

/-- 27a (M-3B / H_27b route). -/
@[expose] def H_Cgen_27 : Prop :=
  ∀ g ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf g = 27 → NoHmatConj g →
    g ∈ commutatorSet Gmat

/-- 54a (M-3B, 3B root). -/
@[expose] def H_Cgen_54 : Prop :=
  ∀ g ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf g = 54 → NoHmatConj g →
    g ∈ commutatorSet Gmat

/-- **H_Cgen′**, exactly the statement of `MLoc/Inputs`, modulo named hypotheses. -/
theorem H_Cgen'_of (hcl : CgenClassif) (h27 : H_Cgen_27) (h54 : H_Cgen_54)
      :
    ∀ g ∈ Subgroup.centralizer ({CFSG.Monster.Existence.tGmat} : Set Gmat),
      (∀ c : Gmat, c * g * c⁻¹ ∉ HmatG) → ¬ GoodRoot g →
      g * CFSG.Monster.Existence.tGmat ∈ commutatorSet Gmat → g ∈ commutatorSet Gmat := by
  intro g hg hnh hgr hgt
  by_cases hconj : IsConj g (g * tGmat)
  · obtain ⟨c, hc'⟩ := isConj_iff.1 hconj
    exact CFSG.LeanEval.Ore.mem_commutatorSet_of_conj c (by rw [hc']; exact hgt)
  · have ho := hcl g hg hnh hgr hconj
    have h11 := H_Cgen_11 g
    simp only [Finset.mem_insert, Finset.mem_singleton] at ho h11
    rcases ho with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact H_Cgen_13 g hg h
    · exact M_cgen_17 g h
    · exact M_cgen_19 g h
    · exact h11 (Or.inl h) hnh
    · exact h11 (Or.inr (Or.inl h)) hnh
    · exact h27 g hg h hnh
    · exact M_cgen_31 g h
    · exact h11 (Or.inr (Or.inr (Or.inl h))) hnh
    · exact h11 (Or.inr (Or.inr (Or.inr (Or.inl h)))) hnh
    · exact M_cgen_47 g h
    · exact h11 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) hnh
    · exact h54 g hg h hnh
    · exact h11 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) hnh
    · exact h11 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))) hnh
    · exact h11 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))) hnh

/-- **H_Cgen** from `H_Cgen′`, `L_Blift` (Ore(B) as `oreB`), `M_hmat` and the good-root rows. -/
theorem H_Cgen_of
    (oreB : ∀ b : NativeSporadic.B, b ∈ commutatorSet NativeSporadic.B)
    (hHmat : ∀ g ∈ HmatG, g ∈ commutatorSet Gmat)
    (hGood : ∀ g ∈ Subgroup.centralizer ({tGmat} : Set Gmat),
      (∀ c : Gmat, c * g * c⁻¹ ∉ HmatG) → GoodRoot g → g ∈ commutatorSet Gmat)
    (hlift : ∀ g ∈ Subgroup.centralizer ({tGmat} : Set Gmat),
      (∀ c : Gmat, c * g * c⁻¹ ∉ HmatG) → ¬ GoodRoot g →
      g * tGmat ∈ commutatorSet Gmat → g ∈ commutatorSet Gmat) :
    ∀ g ∈ Subgroup.centralizer ({tGmat} : Set Gmat), g ∈ commutatorSet Gmat := by
  intro g hg
  by_cases hnh : ∀ c : Gmat, c * g * c⁻¹ ∉ HmatG
  · by_cases hgr : GoodRoot g
    · exact hGood g hg hnh hgr
    · rcases L_Blift oreB g hg with h | h
      · exact h
      · exact hlift g hg hnh hgr h
  · push Not at hnh
    obtain ⟨c, hc⟩ := hnh
    exact CFSG.LeanEval.Ore.mem_commutatorSet_of_conj c (hHmat _ hc)

end CFSG.LeanEval.Ore.M
