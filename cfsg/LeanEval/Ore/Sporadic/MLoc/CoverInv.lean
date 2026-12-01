module

public import LeanEval.Ore.Sporadic.Local.Cover
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group

/-!
# Covering lemma "involution first"

`g` is handled in `C(w)` for an involution `w` commuting with it (every involution is conjugate to
`a` or `b`); otherwise, if some non-trivial element of `⟨g⟩` is conjugate to a member of `S`, in
`C(r)`, `r ∈ S`; otherwise by the residual hypothesis `hrest`.
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

/-- no involution commutes with `g` -/
@[expose] def NoInvolComm (g : G) : Prop := ∀ w : G, orderOf w = 2 → w * g ≠ g * w

/-- some non-trivial power of `g` is conjugate to a member of `S` -/
@[expose] def HasRootIn (S : Set G) (g : G) : Prop :=
  ∃ t ∈ Subgroup.zpowers g, t ≠ 1 ∧ ∃ r ∈ S, IsConj r t

private theorem mem_of_comm_conj {a a' g : G} (c : G) (hca : c * a * c⁻¹ = a')
    (hg : g * a' = a' * g) (h : ∀ x ∈ Subgroup.centralizer ({a} : Set G), x ∈ commutatorSet G) :
    g ∈ commutatorSet G := by
  refine mem_commutatorSet_of_conj c⁻¹ (h _ ?_)
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  rw [Set.mem_singleton_iff.1 hy]
  rw [← hca] at hg
  calc a * (c⁻¹ * g * c⁻¹⁻¹) = c⁻¹ * ((c * a * c⁻¹) * g) * c := by group
    _ = c⁻¹ * (g * (c * a * c⁻¹)) * c := by rw [hg]
    _ = c⁻¹ * g * c⁻¹⁻¹ * a := by group

/-- Covering lemma, involution first. -/
theorem commutatorSet_eq_univ_of_invol [Finite G] (a b : G)
    (hinv : ∀ w : G, orderOf w = 2 → IsConj a w ∨ IsConj b w)
    (hA : ∀ g ∈ Subgroup.centralizer ({a} : Set G), g ∈ commutatorSet G)
    (hB : ∀ g ∈ Subgroup.centralizer ({b} : Set G), g ∈ commutatorSet G)
    (S : Set G) (hS : ∀ r ∈ S, ∀ g ∈ Subgroup.centralizer ({r} : Set G), g ∈ commutatorSet G)
    (hrest : ∀ g : G, NoInvolComm g → ¬ HasRootIn S g → g ∈ commutatorSet G) :
    commutatorSet G = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  by_cases h1 : ∃ w : G, orderOf w = 2 ∧ w * g = g * w
  · obtain ⟨w, hw, hwg⟩ := h1
    rcases hinv w hw with h | h
    · obtain ⟨c, hc⟩ := isConj_iff.1 h
      exact mem_of_comm_conj c hc hwg.symm hA
    · obtain ⟨c, hc⟩ := isConj_iff.1 h
      exact mem_of_comm_conj c hc hwg.symm hB
  · push Not at h1
    by_cases h2 : HasRootIn S g
    · obtain ⟨t, ht, -, r, hr, hrt⟩ := h2
      obtain ⟨c, hc⟩ := isConj_iff.1 hrt
      have hcomm : g * t = t * g := by
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 ht
        rw [← hk]; exact ((Commute.refl g).zpow_right k).eq
      exact mem_of_comm_conj c hc hcomm (hS r hr)
    · exact hrest g (fun w hw => h1 w hw) h2

end CFSG.LeanEval.Ore
