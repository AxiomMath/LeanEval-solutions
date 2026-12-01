module

public import LeanEval.Ore.Lie.F4.GaussH2Defs
public import CFSG.Adapters.TauCetiExceptional.MinusculeAdjoint

/-!
# H2′ W4 helpers: operator identities and grades for `Fjk_xconj`, `entry_mul_xk_neg`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LieType.Chevalley CFSG.LieType.Chevalley.EvenOddRadical
  CFSG.TauCetiBridge.Minuscule

variable {τ : Tag} {K : Type} [Field K]

theorem single_ne_single_of_ne {i i' : Fin τ.rank} (h : i ≠ i') :
    (Pi.single i 1 : Fin τ.rank → ℤ) i' = 0 := by simp [Pi.single_apply, h.symm]

/-- `x_i(c) e_γ = e_γ + c·(sd+1) e_{-α_{i'}}` for `γ + α_i = -α_{i'}`, `i ≠ i'`. -/
theorem xOp_gamma {i i' : Fin τ.rank} (hii : i ≠ i') {γ : Fin τ.rank → ℤ} (hγ : IsRoot τ γ)
    (h : γ + Pi.single i 1 = -Pi.single i' 1) (c : K) :
    xOp τ K i c (Finsupp.single (Sum.inr ⟨γ, hγ⟩) 1) =
      Finsupp.single (Sum.inr ⟨γ, hγ⟩) 1 +
        (c * ((stringDown τ i γ + 1 : ℕ) : K)) •
          Finsupp.single (Sum.inr ⟨-Pi.single i' 1, isRoot_neg_single τ i'⟩) 1 := by
  have hγi : γ = -Pi.single i' 1 - Pi.single i 1 := by rw [← h]; abel
  have h1 : γ ≠ Pi.single i 1 := by
    intro e
    have := congrFun h i
    rw [e] at this
    simp [Pi.single_apply, hii] at this
  have h2 : γ ≠ -Pi.single i 1 := by
    intro e
    have := congrFun h i'
    rw [e] at this
    simp [Pi.single_apply, hii.symm] at this
  have hr1 : IsRoot τ (γ + (1 : ℕ) • Pi.single i 1) := by
    rw [one_smul, h]; exact isRoot_neg_single τ i'
  obtain ⟨-, hint⟩ := isRoot_add_smul_single_iff hγ i h1 h2
  have hup1 : 1 ≤ stringUp τ i γ := by
    have := ((hint 1).1 (by simpa using hr1)).2
    simpa using this
  have hup2 : stringUp τ i γ ≤ 1 := by
    by_contra hc
    have hroot := (hint 2).2 ⟨by omega, by omega⟩
    have e : γ + (2 : ℤ) • Pi.single i 1 = Pi.single i 1 - Pi.single i' 1 := by
      rw [hγi]; module
    rw [e] at hroot
    rcases hroot.nonneg_or_nonpos with hn | hn
    · have := hn i'; simp [Pi.single_apply, hii.symm] at this
    · have := hn i; simp [Pi.single_apply, hii] at this
  have hu : stringUp τ i γ = 1 := le_antisymm hup2 hup1
  rw [← CFSG.TauCetiBridge.BigCell.rootVec_eq_single (L := K) hγ, xOp_rootVec_of_ne' K i c hγ h1 h2, hu]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have e1 : γ + ((1 : ℕ) : ℤ) • Pi.single i 1 = -Pi.single i' 1 := by rw [Nat.cast_one, one_smul, h]
  rw [e1, CFSG.TauCetiBridge.BigCell.rootVec_eq_single (isRoot_neg_single τ i'), CFSG.TauCetiBridge.BigCell.rootVec_eq_single hγ]
  simp [mul_comm]
  exact CFSG.TauCetiBridge.BigCell.rootVec_eq_single hγ

theorem rootVec_apply_inl (β : Fin τ.rank → ℤ) (j : Fin τ.rank) :
    rootVec τ K β (Sum.inl j) = 0 := by
  unfold rootVec
  split_ifs <;> simp

theorem xOp_apply_h (j : Fin τ.rank) (a : K) (v : RootModule τ K) :
    xOp τ K j a v (Sum.inl j) = v (Sum.inl j) +
      a * v (Sum.inr ⟨-Pi.single j 1, isRoot_neg_single τ j⟩) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; ring
  | single c r =>
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
      Finsupp.smul_apply]
    rcases c with i | α
    · rw [xOp, Finsupp.linearCombination_single, one_smul]
      simp [hVec, rootVec_apply_inl, Finsupp.single_apply]
    · rw [xOp, Finsupp.linearCombination_single, one_smul]
      by_cases h1 : α.1 = Pi.single j 1
      · have : α.1 ≠ -Pi.single j 1 := by
          rw [h1]; exact single_ne_neg_single j
        simp [h1, Finsupp.single_apply]
        intro hα
        exact absurd (congrArg Subtype.val hα) this
      · dsimp only
        rw [if_neg h1]
        by_cases h2 : α.1 = -Pi.single j 1
        · have hα : α = ⟨-Pi.single j 1, isRoot_neg_single τ j⟩ := Subtype.ext h2
          subst hα
          simp [hVec, rootVec_apply_inl]
          ring
        · rw [if_neg h2]
          have h3 : α ≠ ⟨-Pi.single j 1, isRoot_neg_single τ j⟩ := fun e => h2 (by rw [e])
          simp [Finsupp.finset_sum_apply, rootVec_apply_inl, Finsupp.single_apply, h3]

theorem pdeg_single (k j : Fin τ.rank) :
    parabolicDegree τ {k} (Pi.single j 1 : Fin τ.rank → ℤ) = if j = k then 0 else 1 := by
  have := parabolicDegree_smul_single (τ := τ) {k} 1 j
  rw [one_smul] at this
  rw [this]; simp

theorem grade_negj {j k : Fin τ.rank} (hjk : j ≠ k) (h : IsRoot τ (-Pi.single j 1)) :
    gradeBy (degreeHom τ {k}) (Sum.inr ⟨-Pi.single j 1, h⟩ : Label τ) = -1 := by
  simp [gradeBy, degreeHom_apply, Label.latticeWeight, parabolicDegree_neg, pdeg_single, hjk]

theorem grade_gamma {j k : Fin τ.rank} (hjk : j ≠ k) (h : IsRoot τ (-(Pi.single j 1 + Pi.single k 1))) :
    gradeBy (degreeHom τ {k}) (Sum.inr ⟨-(Pi.single j 1 + Pi.single k 1), h⟩ : Label τ) = -1 := by
  simp [gradeBy, degreeHom_apply, Label.latticeWeight, parabolicDegree_neg, parabolicDegree_add,
    pdeg_single, hjk]

theorem xOp_negk (k : Fin τ.rank) (b : K) :
    xOp τ K k b (Finsupp.single (Sum.inr ⟨-Pi.single k 1, isRoot_neg_single τ k⟩) 1) =
      Finsupp.single (Sum.inr ⟨-Pi.single k 1, isRoot_neg_single τ k⟩) 1 +
        b • Finsupp.single (Sum.inl k) 1 +
        b ^ 2 • Finsupp.single (Sum.inr ⟨Pi.single k 1, isRoot_single τ k⟩) 1 := by
  have := xOp_rootVec_neg_single' (τ := τ) (L := K) k b
  rw [CFSG.TauCetiBridge.BigCell.rootVec_eq_single (isRoot_neg_single τ k),
    CFSG.TauCetiBridge.BigCell.rootVec_eq_single (isRoot_single τ k)] at this
  exact this

section entries
variable {j k : Fin τ.rank} (hjk : j ≠ k) {q : ModGL τ K} (hq : q ∈ Rad τ K k) (b : K)

include hjk hq

theorem U_Lk_h : ((q * xUnit τ K k b : ModGL τ K) : Module.End K (RootModule τ K))
    (Finsupp.single (Sum.inr ⟨-Pi.single k 1, isRoot_neg_single τ k⟩) 1) (Sum.inl j) = 0 := by
  have hR := Rad_raises k hq
  rw [Units.val_mul, Module.End.mul_apply, coe_xUnit, xOp_negk, map_add, map_add, map_smul,
    map_smul, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    hR _ _ (by rw [grade_inl, grade_neg]), hR _ _ (by rw [grade_inl, grade_inl]),
    hR _ _ (by rw [grade_inl, grade_pm])]
  simp [Finsupp.single_apply, hjk]

theorem U_Lk_Lj : ((q * xUnit τ K k b : ModGL τ K) : Module.End K (RootModule τ K))
    (Finsupp.single (Sum.inr ⟨-Pi.single k 1, isRoot_neg_single τ k⟩) 1)
      (Sum.inr ⟨-Pi.single j 1, isRoot_neg_single τ j⟩) = 0 := by
  have hR := Rad_raises k hq
  rw [Units.val_mul, Module.End.mul_apply, coe_xUnit, xOp_negk, map_add, map_add, map_smul,
    map_smul, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    hR _ _ (by rw [grade_negj hjk, grade_neg]; norm_num),
    hR _ _ (by rw [grade_negj hjk, grade_inl]; norm_num),
    hR _ _ (by rw [grade_negj hjk, grade_pm]; norm_num)]
  have : (⟨-Pi.single j 1, isRoot_neg_single τ j⟩ : {v // IsRoot τ v}) ≠
      ⟨-Pi.single k 1, isRoot_neg_single τ k⟩ := fun e => hjk (by
        have := congrFun (neg_injective (congrArg Subtype.val e)) j
        simpa [Pi.single_apply] using this)
  have h2 : (⟨-Pi.single j 1, isRoot_neg_single τ j⟩ : {v // IsRoot τ v}) ≠
      ⟨Pi.single k 1, isRoot_single τ k⟩ := fun e => by
        have := congrFun (congrArg Subtype.val e) j
        simp [Pi.single_apply, hjk] at this
  simp [Finsupp.single_apply, this, h2]

theorem U_gamma_Lj (hadj : IsRoot τ (Pi.single j 1 + Pi.single k 1)) :
    ((q * xUnit τ K k b : ModGL τ K) : Module.End K (RootModule τ K))
      (Finsupp.single (Sum.inr ⟨-(Pi.single j 1 + Pi.single k 1), IsRoot.neg hadj⟩) 1)
      (Sum.inr ⟨-Pi.single j 1, isRoot_neg_single τ j⟩) =
    b * ((stringDown τ k (-(Pi.single j 1 + Pi.single k 1)) + 1 : ℕ) : K) := by
  have hR := Rad_raises k hq
  have h : (-(Pi.single j 1 + Pi.single k 1) + Pi.single k 1 : Fin τ.rank → ℤ) = -Pi.single j 1 := by
    abel
  rw [Units.val_mul, Module.End.mul_apply, coe_xUnit, xOp_gamma hjk.symm (IsRoot.neg hadj) h b,
    map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
    hR _ _ (by rw [grade_gamma hjk, grade_negj hjk]), hR _ _ le_rfl]
  have hne : (⟨-Pi.single j 1, isRoot_neg_single τ j⟩ : {v // IsRoot τ v}) ≠
      ⟨-(Pi.single j 1 + Pi.single k 1), IsRoot.neg hadj⟩ := fun e => by
    have := congrFun (congrArg Subtype.val e) k
    simp [Pi.single_apply, hjk.symm] at this
  simp [Finsupp.single_apply, hne.symm]
end entries

theorem N_ne_zero {j k : Fin τ.rank} (hU : UnitStr τ K) (hjk : j ≠ k)
    (hadj : IsRoot τ (Pi.single j 1 + Pi.single k 1)) :
    ((stringDown τ k (-(Pi.single j 1 + Pi.single k 1)) + 1 : ℕ) : K) ≠ 0 := by
  have h : (-(Pi.single j 1 + Pi.single k 1) + Pi.single k 1 : Fin τ.rank → ℤ) = -Pi.single j 1 := by
    abel
  refine hU.2.1 k _ (IsRoot.neg hadj) ?_ ?_ (by rw [h]; exact isRoot_neg_single τ j)
  · intro e
    have := congrFun e j
    simp [Pi.single_apply, hjk] at this
  · intro e
    have := congrFun e j
    simp [Pi.single_apply, hjk] at this

end CFSG.LeanEval.Ore.Chev
