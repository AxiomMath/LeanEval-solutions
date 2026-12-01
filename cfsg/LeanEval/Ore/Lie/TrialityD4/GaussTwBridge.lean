module

public import LeanEval.Ore.Lie.TrialityD4.GaussTwDirt
public import LeanEval.Ore.Lie.F4.GaussLevi
public import CFSG.LieType.Chevalley.PinnedBridge

/-!
# ³D₄ item I3(C): bridge from the twisted radical to the untwisted radical of the representative
simple root, so that the untwisted `D₄` entry lemmas apply.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg.TwistedD4
  CFSG.LieType.Steinberg CFSG.LieType.RootSystem CFSG.LieType.Steinberg.Adjoint
  CFSG.LeanEval.Ore.GaussAbstract

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

/-- height of a D₄ root with `orbitSum = c • β` is `c * ht β`. -/
theorem height_of_orbitSum {α : Fin d4.rank → ℤ} {β : Fin (Tag.rank .G2) → ℤ} {c : ℕ}
    (h : orbitSum orbitMap α = c • β) : height α = c * ht β := by
  have e : ∑ j, orbitSum orbitMap α j = ∑ i, α i := by
    unfold orbitSum
    exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ _) _
  have e2 : ∑ j, (c • β) j = c * ht β := by
    simp [ht, Finset.mul_sum]
  rw [h] at e
  unfold height
  rw [← e, e2]

theorem phiOut_le_pdeg (j : Fin (Tag.rank .G2)) {α : Fin d4.rank → ℤ} (hnn : ∀ i, 0 ≤ α i) :
    phiOut j α ≤ (parabolicDegree d4 {repD4 j} α : ℝ) := by
  classical
  rw [phiOut_apply]
  unfold parabolicDegree
  push_cast
  have e : (∑ x : Fin d4.rank, if x ∈ ({repD4 j} : Set (Fin d4.rank)) then (0 : ℝ) else (α x : ℝ)) =
      ∑ x ∈ Finset.univ.filter (fun x => x ≠ repD4 j), (α x : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x = repD4 j <;> simp [h]
  rw [e]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => by exact_mod_cast hnn i
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro e; apply hi; rw [e, orbitMap_repD4]

theorem coe_xPar_eq_pinnedX' {γ : Fin d4.rank → ℤ} (hγ : IsRoot d4 γ) (c : K) :
    ((xPar (rootOperatorFamily d4) γ c : ↥(adjointGroup d4 K)) : ModGL d4 K) =
      pinnedX d4 K γ (((rootOperatorFamily d4).pinnedFamilySign γ : K) * c) := by
  rw [(rootOperatorFamily d4).pinnedX_eq_eltUnit K hγ, ← mul_assoc,
    (rootOperatorFamily d4).pinnedFamilySign_mul_self K γ, one_mul, xPar_of_isRoot hγ]
  rfl

/-- Elements of the twisted radical `Rad j` lie in the untwisted radical of `repD4 j`. -/
theorem rad_mem_unt (j : Fin (Tag.rank .G2)) {q : twistedGroup σ} (hq : q ∈ Rad (σ := σ) j) :
    (((q : adjointGroup d4 K) : ModGL d4 K)) ∈ CFSG.LeanEval.Ore.Chev.Rad d4 K (repD4 j) := by
  obtain ⟨j', hjj⟩ := exists_other j
  let ψ : twistedGroup σ →* ModGL d4 K := (adjointGroup d4 K).subtype.comp (twistedGroup σ).subtype
  have hle : Rad (σ := σ) j ≤ (CFSG.LeanEval.Ore.Chev.Rad d4 K (repD4 j)).comap ψ := by
    refine iSup₂_le fun β hβ => ?_
    intro x hx
    rw [mem_twistedRootGroup] at hx
    have hx1 := (Subgroup.mem_inf.1 hx).1
    have key : (⨆ α ∈ {α : Fin d4.rank → ℤ | IsRoot d4 α}, ⨆ (_ : ∃ c : ℕ, 0 < c ∧
        orbitSum orbitMap α = c • β), rootGroup (rootOperatorFamily d4) K α) ≤
        (CFSG.LeanEval.Ore.Chev.Rad d4 K (repD4 j)).comap (adjointGroup d4 K).subtype := by
      refine iSup₂_le fun α hα => iSup_le fun ⟨c, hc, he⟩ => ?_
      intro g hg
      have hf := phiOut_fibre hjj hβ.1 hβ.2.1 hβ.2.2 hc he
      have hpos : 0 < height α := by
        rw [height_of_orbitSum he]; exact mul_pos (by exact_mod_cast hc) hβ.2.1
      have hnn := (IsRoot.height_pos_iff hα).1 hpos
      have hdeg : parabolicDegree d4 {repD4 j} α ≠ 0 := by
        intro h0
        have := phiOut_le_pdeg j hnn
        rw [h0] at this
        simp at this
        linarith
      have hmem : α ∈ parabolicRadicalRoots d4 {repD4 j} :=
        mem_parabolicRadicalRoots_of_degree hα hpos hdeg
      rw [rootGroup_of_isRoot hα, RootOperatorFamily.mem_rootSubgroup] at hg
      obtain ⟨c0, rfl⟩ := hg
      have e := coe_xPar_eq_pinnedX' (K := K) (γ := α) hα c0
      rw [xPar_of_isRoot hα] at e
      show ((((rootOperatorFamily d4).eltElement ⟨α, hα⟩ c0 : adjointGroup d4 K)) : ModGL d4 K) ∈
        CFSG.LeanEval.Ore.Chev.Rad d4 K (repD4 j)
      rw [e]
      exact pinnedX_mem_rootSpan hmem _
    exact key hx1
  exact hle hq

end CFSG.LeanEval.Ore.TrialityD4Core
