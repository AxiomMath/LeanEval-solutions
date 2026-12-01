module

public import LeanEval.Ore.Sporadic.MLoc.CoverInv

/-!
# Covering lemma "involution first", weak form

Same as `commutatorSet_eq_univ_of_invol`, but the hypothesis on the roots `r ∈ S` is only needed for
`g ∈ C(r)` with `r ∈ ⟨g⟩` and no involution commuting with `g` (both are preserved by conjugation).
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

private theorem mem_of_comm_conj' {a a' g : G} (c : G) (hca : c * a * c⁻¹ = a')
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

/-- Covering lemma, involution first, with the weak hypothesis `hS` (root in `⟨g⟩`, no commuting
involution). -/
theorem commutatorSet_eq_univ_of_invol' [Finite G] (a b : G)
    (hinv : ∀ w : G, orderOf w = 2 → IsConj a w ∨ IsConj b w)
    (hA : ∀ g ∈ Subgroup.centralizer ({a} : Set G), g ∈ commutatorSet G)
    (hB : ∀ g ∈ Subgroup.centralizer ({b} : Set G), g ∈ commutatorSet G)
    (S : Set G) (hS : ∀ r ∈ S, ∀ g ∈ Subgroup.centralizer ({r} : Set G),
      r ∈ Subgroup.zpowers g → NoInvolComm g → g ∈ commutatorSet G)
    (hrest : ∀ g : G, NoInvolComm g → ¬ HasRootIn S g → g ∈ commutatorSet G) :
    commutatorSet G = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  by_cases h1 : ∃ w : G, orderOf w = 2 ∧ w * g = g * w
  · obtain ⟨w, hw, hwg⟩ := h1
    rcases hinv w hw with h | h
    · obtain ⟨c, hc⟩ := isConj_iff.1 h
      exact mem_of_comm_conj' c hc hwg.symm hA
    · obtain ⟨c, hc⟩ := isConj_iff.1 h
      exact mem_of_comm_conj' c hc hwg.symm hB
  · push Not at h1
    by_cases h2 : HasRootIn S g
    · obtain ⟨t, ht, -, r, hr, hrt⟩ := h2
      obtain ⟨c, hc⟩ := isConj_iff.1 hrt
      have hcomm : g * t = t * g := by
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 ht
        rw [← hk]; exact ((Commute.refl g).zpow_right k).eq
      have hcg : c⁻¹ * g * c⁻¹⁻¹ ∈ Subgroup.centralizer ({r} : Set G) := by
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff.1 hy]
        rw [← hc] at hcomm
        calc r * (c⁻¹ * g * c⁻¹⁻¹) = c⁻¹ * ((c * r * c⁻¹) * g) * c := by group
          _ = c⁻¹ * (g * (c * r * c⁻¹)) * c := by rw [hcomm]
          _ = c⁻¹ * g * c⁻¹⁻¹ * r := by group
      have hz : r ∈ Subgroup.zpowers (c⁻¹ * g * c⁻¹⁻¹) := by
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 ht
        refine Subgroup.mem_zpowers_iff.2 ⟨k, ?_⟩
        have : (c⁻¹ * g * c⁻¹⁻¹) ^ k = c⁻¹ * g ^ k * c⁻¹⁻¹ := by
          simpa using (map_zpow (MulAut.conj c⁻¹) g k).symm
        rw [this, hk, ← hc]; group
      have hn : NoInvolComm (c⁻¹ * g * c⁻¹⁻¹) := by
        intro w hw hcomm'
        refine h1 (c * w * c⁻¹) ?_ ?_
        · rw [← hw]
          exact orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective w
        · calc c * w * c⁻¹ * g = c * (w * (c⁻¹ * g * c⁻¹⁻¹)) * c⁻¹ := by group
          _ = c * ((c⁻¹ * g * c⁻¹⁻¹) * w) * c⁻¹ := by rw [hcomm']
          _ = g * (c * w * c⁻¹) := by group
      exact mem_commutatorSet_of_conj c⁻¹ (hS r hr _ hcg hz hn)
    · exact hrest g (fun w hw => h1 w hw) h2

end CFSG.LeanEval.Ore
