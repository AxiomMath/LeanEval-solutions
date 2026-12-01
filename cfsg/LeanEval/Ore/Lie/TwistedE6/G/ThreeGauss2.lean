module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeGauss1
public import LeanEval.Ore.Lie.TwistedE6.G.Z0Tor

/-!
# ²E₆(3), relative node 1: the torus bit

At `|F_q| = 3` every element `t` of `⨆ j, hHat k θ j` is `D` or `tt₂(-1) * D` with
`D ∈ G1N (nf 1)`; the second case is the "bad coset" of the Levi quotient `L/G1 ≅ C₂`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal
  CFSG.LieType.CurtisTits CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

include hθ in
/-- the rank-one torus of a root group of weight `0` at node `nf 1` lies in `G1N (nf 1)` -/
theorem hHat_le_G1N1 {i : Fin (Tag.rank .F4)} (hi : i ≠ nf 1) :
    hHat k θ i ≤ G1N k θ (nf 1) := by
  refine (hHat_le_rankOne θ hθ i).trans (sup_le ?_ ?_)
  · refine rootGroup_le_G1N (nf 1) (IsRoot.basis _) ?_
    exact Pi.single_eq_of_ne (Ne.symm hi) _
  · refine rootGroup_le_G1N (nf 1) (IsRoot.neg (IsRoot.basis _)) ?_
    rw [Pi.neg_apply, Pi.single_eq_of_ne (Ne.symm hi), neg_zero]

include hθ in
/-- elements of `hHat (nf 1)` are `tt` of the fixed node `⟨2, _⟩` -/
theorem hHat_nf1_eq {x : fixedGroup k θ} (hx : x ∈ hHat k θ (nf 1)) :
    ∃ u : (Apar θ ⟨2, by decide⟩)ˣ, x = tt hθ ⟨2, by decide⟩ u := by
  rw [hHat, Subgroup.mem_subgroupOf] at hx
  obtain ⟨v, hv⟩ := hx
  have hν : Units.map (θ : k →* k) (v : kˣ) = (v : kˣ) := Units.ext ((mem_fixedUnits θ).1 v.2)
  refine ⟨fx2 (v : kˣ) hν 1, Subtype.ext ?_⟩
  rw [tt2_val hθ, map_fx2, zpow_one]
  exact hv.symm

theorem units_pm_one' (hk : Nat.card (fixedFieldE6 θ) = 3) (u : (fixedFieldE6 θ)ˣ) :
    u = 1 ∨ u = -1 := by
  haveI : Fintype (fixedFieldE6 θ) := Fintype.ofFinite _
  have hc : Fintype.card (fixedFieldE6 θ) = 3 := by rw [← Nat.card_eq_fintype_card]; exact hk
  have h2 : (u : fixedFieldE6 θ) ^ 2 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one (u : fixedFieldE6 θ) u.ne_zero
    rwa [hc] at this
  have h3 : (u : fixedFieldE6 θ) * u = 1 := by rw [← sq]; exact h2
  rcases mul_self_eq_one_iff.1 h3 with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext h)

theorem units_pm_one (hk : Nat.card (fixedFieldE6 θ) = 3) (u : (Apar θ ⟨2, by decide⟩)ˣ) :
    u = 1 ∨ u = -1 := units_pm_one' hk u

include hθ in
/-- **Torus bit at node 1, `|F_q| = 3`.** -/
theorem torus_bit (hk : Nat.card (fixedFieldE6 θ) = 3) {t : fixedGroup k θ}
    (ht : t ∈ ⨆ i, hHat k θ i) :
    t ∈ G1N k θ (nf 1) ∨ (tt hθ ⟨2, by decide⟩ (-1) * t ∈ G1N k θ (nf 1) ∧
      t * tt hθ ⟨2, by decide⟩ (-1) ∈ G1N k θ (nf 1)) := by
  have hext := twistedDatum_steinbergExtras θ hθ
  set Dg : Subgroup (fixedGroup k θ) := ⨆ i, ⨆ (_ : i ≠ nf 1), hHat k θ i with hDg
  have hDG : Dg ≤ G1N k θ (nf 1) := iSup_le fun i => iSup_le fun hi => hHat_le_G1N1 hθ hi
  have hsplit : (⨆ i, hHat k θ i) ≤ hHat k θ (nf 1) ⊔ Dg := by
    refine iSup_le fun i => ?_
    by_cases hi : i = nf 1
    · subst hi; exact le_sup_left
    · exact le_sup_of_le_right (le_iSup_of_le i (le_iSup_of_le hi le_rfl))
  have hcomm : Dg ≤ Subgroup.centralizer (hHat k θ (nf 1) : Set (fixedGroup k θ)) :=
    iSup_le fun i => iSup_le fun _ d hd => Subgroup.mem_centralizer_iff.2 fun x hx =>
      (hext.torus_commute (nf 1) i x hx d hd).eq
  have hnorm : hHat k θ (nf 1) ≤ Subgroup.normalizer (Dg : Set (fixedGroup k θ)) :=
    (Subgroup.le_centralizer_iff.2 hcomm).trans (Subgroup.centralizer_le_normalizer _)
  have h := hsplit ht
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ hnorm, Set.mem_mul] at h
  obtain ⟨x, hx, D, hD, rfl⟩ := h
  obtain ⟨u, rfl⟩ := hHat_nf1_eq hθ hx
  have hDG' := hDG hD
  rcases units_pm_one hk u with rfl | rfl
  · rw [tt_one, one_mul]; exact Or.inl hDG'
  · have hsq : tt hθ ⟨2, by decide⟩ (-1) * tt hθ ⟨2, by decide⟩ (-1) = (1 : fixedGroup k θ) := by
      rw [← tt_mul, show (-1 : (Apar θ ⟨2, by decide⟩)ˣ) * -1 = 1 by simp, tt_one]
    have hDc : D * tt hθ ⟨2, by decide⟩ (-1) = tt hθ ⟨2, by decide⟩ (-1) * D :=
      (Subgroup.mem_centralizer_iff.1 (hcomm hD) _ hx).symm ▸ rfl
    refine Or.inr ⟨?_, ?_⟩
    · rw [← mul_assoc, hsq, one_mul]; exact hDG'
    · rw [mul_assoc, hDc, ← mul_assoc, hsq, one_mul]; exact hDG'

end CFSG.LeanEval.Ore.TwistedE6Core
