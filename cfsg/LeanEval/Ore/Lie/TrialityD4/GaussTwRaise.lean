module

public import LeanEval.Ore.Lie.TrialityD4.Inst
public import CFSG.LieType.Chevalley.EvenOddCentralizerRadicalOpposite

/-!
# ³D₄: the radical `Rad j` raises the outside grading (item I2(a))
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg.TwistedD4
  CFSG.LieType.Steinberg CFSG.LieType.Chevalley.EvenOddRadical CFSG.LieType.RootSystem CFSG.LieType.Steinberg.Adjoint

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

/-- Grading by the coefficients outside the orbit of the relative simple root `j`. -/
@[expose] def phiOut (j : Fin (Tag.rank .G2)) : (Fin d4.rank → ℤ) →+ ℝ where
  toFun v := ∑ i ∈ Finset.univ.filter (fun i => orbitMap i ≠ j), (v i : ℝ)
  map_zero' := by simp
  map_add' u v := by simp [Finset.sum_add_distrib]

theorem phiOut_apply (j : Fin (Tag.rank .G2)) (v : Fin d4.rank → ℤ) :
    phiOut j v = ∑ i ∈ Finset.univ.filter (fun i => orbitMap i ≠ j), (v i : ℝ) := rfl

theorem g2_pos_coord : ∀ β ∈ rootFinset Tag.G2, 0 < ht β →
    ∀ j j' : Fin (Tag.rank .G2), j ≠ j' → β ≠ Pi.single j 1 → 1 ≤ β j' := by
  decide +kernel

theorem phiOut_fibre {j j' : Fin (Tag.rank .G2)} (hjj : j ≠ j') {β : Fin (Tag.rank .G2) → ℤ}
    (hβ : IsRoot .G2 β) (hpos : 0 < ht β) (hne : β ≠ Pi.single j 1) {c : ℕ} (hc : 0 < c)
    {α : Fin d4.rank → ℤ} (hα : orbitSum orbitMap α = c • β) : 1 ≤ phiOut j α := by
  have hk : ∀ k : Fin (Tag.rank .G2), k ≠ j ↔ k = j' := by
    intro k
    have key : ∀ (j j' k : Fin 2), j ≠ j' → (k ≠ j ↔ k = j') := by decide
    exact key j j' k hjj
  have h1 : phiOut j α = ((orbitSum orbitMap α j' : ℤ) : ℝ) := by
    rw [phiOut_apply, orbitSum]
    push_cast
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp [hk]
  have h2 : 1 ≤ β j' := g2_pos_coord β (mem_rootFinset.2 hβ) hpos j j' hjj hne
  rw [h1, hα]
  have : (1 : ℤ) ≤ (c • β) j' := by
    simp only [Pi.smul_apply, nsmul_eq_mul]
    nlinarith
  exact_mod_cast this

/-- The grading of labels by `phiOut j`. -/
@[expose] def wtOut (j : Fin (Tag.rank .G2)) (a : Label d4) : ℝ := phiOut j (labelWt d4 a)

theorem elt_sub_one_raises (j : Fin (Tag.rank .G2)) (α : Root d4) (h1 : 1 ≤ phiOut j α.1) (c : K) :
    LabelRaises (K := K) (wtOut j) 1 ((rootOperatorFamily d4).elt K α c - 1) := by
  intro a b hab
  rw [LinearMap.sub_apply, Module.End.one_apply, Finsupp.sub_apply] at hab
  obtain ⟨k, hk, hab'⟩ := (rootOperatorFamily d4).elt_weight_shift α c a b hab
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold wtOut
  rw [hab', map_add, map_nsmul, nsmul_eq_mul]
  nlinarith

theorem rootGroup_raises (j : Fin (Tag.rank .G2)) {α : Fin d4.rank → ℤ} (hα : IsRoot d4 α)
    (h1 : 1 ≤ phiOut j α) {g : adjointGroup d4 K}
    (hg : g ∈ rootGroup (rootOperatorFamily d4) K α) :
    (g : ModGL d4 K) ∈ labelRaisingSubgroup d4 K (wtOut j) 1 zero_le_one := by
  rw [rootGroup_of_isRoot hα, RootOperatorFamily.mem_rootSubgroup] at hg
  obtain ⟨c, rfl⟩ := hg
  rw [mem_labelRaisingSubgroup]
  refine ⟨?_, ?_⟩
  · have := elt_sub_one_raises (K := K) j ⟨α, hα⟩ h1 c
    simpa using this
  · have e : (((rootOperatorFamily d4).eltElement ⟨α, hα⟩ c : adjointGroup d4 K) : ModGL d4 K)⁻¹ =
        (rootOperatorFamily d4).eltUnit K ⟨α, hα⟩ (-c) := by
      simp [RootOperatorFamily.eltUnit_inv]
    rw [e]
    have := elt_sub_one_raises (K := K) j ⟨α, hα⟩ h1 (-c)
    simpa using this

theorem exists_other (j : Fin (Tag.rank .G2)) : ∃ j' : Fin (Tag.rank .G2), j ≠ j' := by
  have : ∀ j : Fin 2, ∃ j' : Fin 2, j ≠ j' := by decide
  exact this j

/-- Elements of `Rad j` raise the outside grading by `≥ 1`. -/
theorem rad_mem_labelRaising (j : Fin (Tag.rank .G2)) {q : twistedGroup σ} (hq : q ∈ Rad (σ := σ) j) :
    (((q : adjointGroup d4 K) : ModGL d4 K)) ∈ labelRaisingSubgroup d4 K (wtOut j) 1 zero_le_one := by
  obtain ⟨j', hjj⟩ := exists_other j
  let ψ : twistedGroup σ →* ModGL d4 K := (adjointGroup d4 K).subtype.comp (twistedGroup σ).subtype
  have hle : Rad (σ := σ) j ≤ (labelRaisingSubgroup d4 K (wtOut j) 1 zero_le_one).comap ψ := by
    refine iSup₂_le fun β hβ => ?_
    intro x hx
    rw [mem_twistedRootGroup] at hx
    have hx1 := (Subgroup.mem_inf.1 hx).1
    have key : (⨆ α ∈ {α : Fin d4.rank → ℤ | IsRoot d4 α}, ⨆ (_ : ∃ c : ℕ, 0 < c ∧
        orbitSum orbitMap α = c • β), rootGroup (rootOperatorFamily d4) K α) ≤
        (labelRaisingSubgroup d4 K (wtOut j) 1 zero_le_one).comap (adjointGroup d4 K).subtype := by
      refine iSup₂_le fun α hα => iSup_le fun ⟨c, hc, he⟩ => ?_
      intro g hg
      exact rootGroup_raises j hα (phiOut_fibre hjj hβ.1 hβ.2.1 hβ.2.2 hc he) hg
    exact key hx1
  exact hle hq

end CFSG.LeanEval.Ore.TrialityD4Core
