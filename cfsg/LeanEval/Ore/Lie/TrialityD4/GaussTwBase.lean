module

public import LeanEval.Ore.Lie.TrialityD4.GaussTwCoord
public import LeanEval.Ore.Lie.TrialityD4.GaussTwTM
public import LeanEval.Ore.Lie.TrialityD4.GaussTwRaiseStep
public import LeanEval.Ore.Lie.GaussAbstract.BaseNondeg
public import LeanEval.Ore.Lie.F4.GaussH2Base
public import LeanEval.Ore.Lie.TrialityD4.GaussTwLowerStep

/-!
# ³D₄ item I3(B): the base case of the twisted H2′

Skeleton: the level machinery on the `D₄` matrix of a twisted element (`tM`), and the five
matrix-level inputs `tw_raises_*`, `tw_lowers_*`, `tw_lower_step`, `tw_raise_step`, `tor_trivial`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.LeanEval.Ore.Chev CFSG.Blueprint.Chevalley
  CFSG.LieType.Steinberg.TwistedD4 CFSG.TauCetiBridge.BigCell

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

section Levels

open CFSG.LieType.Chevalley CFSG.LieType.Chevalley.EvenOddRadical CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Adjoint

theorem elt_sub_one_raises_gen (φ : (Fin d4.rank → ℤ) →+ ℝ) (α : Root d4) (h1 : 1 ≤ φ α.1) (c : K) :
    LabelRaises (K := K) (gradeBy φ) 1 ((rootOperatorFamily d4).elt K α c - 1) := by
  intro a b hab
  rw [LinearMap.sub_apply, Module.End.one_apply, Finsupp.sub_apply] at hab
  obtain ⟨k, hk, hab'⟩ := (rootOperatorFamily d4).elt_weight_shift α c a b hab
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e : ∀ l : Label d4, gradeBy φ l = φ (labelWt d4 l) := fun l => rfl
  rw [e, e, hab', map_add, map_nsmul, nsmul_eq_mul]
  have hφ : 0 ≤ φ α.1 := by linarith
  nlinarith

theorem rootGroup_raises_gen (φ : (Fin d4.rank → ℤ) →+ ℝ) {α : Fin d4.rank → ℤ} (hα : IsRoot d4 α)
    (h1 : 1 ≤ φ α) {g : adjointGroup d4 K}
    (hg : g ∈ rootGroup (rootOperatorFamily d4) K α) :
    (g : ModGL d4 K) ∈ labelRaisingSubgroup d4 K (gradeBy φ) 1 zero_le_one := by
  rw [rootGroup_of_isRoot hα, RootOperatorFamily.mem_rootSubgroup] at hg
  obtain ⟨c, rfl⟩ := hg
  rw [mem_labelRaisingSubgroup]
  refine ⟨?_, ?_⟩
  · have := elt_sub_one_raises_gen (K := K) φ ⟨α, hα⟩ h1 c
    simpa using this
  · have e : (((rootOperatorFamily d4).eltElement ⟨α, hα⟩ c : adjointGroup d4 K) : ModGL d4 K)⁻¹ =
        (rootOperatorFamily d4).eltUnit K ⟨α, hα⟩ (-c) := by
      simp [RootOperatorFamily.eltUnit_inv]
    rw [e]
    have := elt_sub_one_raises_gen (K := K) φ ⟨α, hα⟩ h1 (-c)
    simpa using this

theorem pos_mem_raising {U : twistedGroup σ} (hU : U ∈ Pos (σ := σ)) :
    (((U : adjointGroup d4 K) : ModGL d4 K)) ∈
      labelRaisingSubgroup d4 K (gradeBy (Chev.htHom d4)) 1 zero_le_one := by
  have hU' : U ∈ ⨆ β ∈ {β : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 β ∧ (fun h => 0 < h) (ht β)},
      twistedRootGroup σ β := by
    unfold Pos at hU
    unfold CFSG.LieType.Steinberg.posUnipotent at hU
    rw [twisted_setOf_pos_eq] at hU
    exact hU
  have h := iSup_twistedRootGroup_le σ (fun h => 0 < h) hU'
  rw [Subgroup.mem_comap] at h
  have key : (⨆ γ ∈ {γ : Fin d4.rank → ℤ | IsRoot d4 γ ∧ 0 < ht γ}, rootGroup (rootOperatorFamily d4) K γ) ≤
      (labelRaisingSubgroup d4 K (gradeBy (Chev.htHom d4)) 1 zero_le_one).comap (adjointGroup d4 K).subtype := by
    refine iSup₂_le fun γ hγ g hg => ?_
    refine rootGroup_raises_gen _ hγ.1 ?_ hg
    simp only [Chev.htHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have : (1 : ℤ) ≤ ht γ := hγ.2
    exact_mod_cast this
  exact key h

theorem tw_raises_one {U : twistedGroup σ} (hU : U ∈ Pos (σ := σ)) :
    RaisesHt 1 (tM U - 1) := by
  have h := (pos_mem_raising hU).1
  have e : tM U - 1 = natMat d4 K ((((U : adjointGroup d4 K) : ModGL d4 K) :
      Module.End K (RootModule d4 K)) - 1) := by simp [tM]
  rw [e]
  exact raisesHt_of_labelRaises (m := 1) (by simpa using h)

end Levels

section Levels2

open CFSG.LieType.Chevalley CFSG.LieType.Chevalley.EvenOddRadical CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Adjoint

theorem neg_mem_raising {V : twistedGroup σ} (hV : V ∈ Neg (σ := σ)) :
    (((V : adjointGroup d4 K) : ModGL d4 K)) ∈
      labelRaisingSubgroup d4 K (gradeBy (-Chev.htHom d4)) 1 zero_le_one := by
  have hV' : V ∈ ⨆ β ∈ {β : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 β ∧ (fun h => h < 0) (ht β)},
      twistedRootGroup σ β := by
    unfold Neg at hV
    unfold CFSG.LieType.Steinberg.negUnipotent at hV
    rw [twisted_setOf_neg_eq] at hV
    exact hV
  have h := iSup_twistedRootGroup_le σ (fun h => h < 0) hV'
  rw [Subgroup.mem_comap] at h
  have key : (⨆ γ ∈ {γ : Fin d4.rank → ℤ | IsRoot d4 γ ∧ ht γ < 0}, rootGroup (rootOperatorFamily d4) K γ) ≤
      (labelRaisingSubgroup d4 K (gradeBy (-Chev.htHom d4)) 1 zero_le_one).comap (adjointGroup d4 K).subtype := by
    refine iSup₂_le fun γ hγ g hg => ?_
    refine rootGroup_raises_gen _ hγ.1 ?_ hg
    simp only [AddMonoidHom.neg_apply, Chev.htHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have : ht γ ≤ -1 := by have := hγ.2; omega
    have h3 : ((ht γ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast this
    have h4 : ((height γ : ℤ) : ℝ) = ((ht γ : ℤ) : ℝ) := rfl
    linarith
  exact key h

theorem tw_lowers_one {V : twistedGroup σ} (hV : V ∈ Neg (σ := σ)) :
    LowersHt 1 (tM V - 1) := by
  have h := (neg_mem_raising hV).1
  have e : tM V - 1 = natMat d4 K ((((V : adjointGroup d4 K) : ModGL d4 K) :
      Module.End K (RootModule d4 K)) - 1) := by simp [tM]
  rw [e]
  exact lowersHt_of_labelRaises (m := 1) (by simpa using h)

theorem phiOut_add_phiOut (v : Fin d4.rank → ℤ) :
    phiOut ⟨0, by decide⟩ v + phiOut ⟨1, by decide⟩ v = Chev.htHom d4 v := by
  simp only [phiOut_apply, Chev.htHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have h : ∀ i : Fin d4.rank, (orbitMap i ≠ (⟨0, by decide⟩ : Fin (Tag.rank .G2))) ↔
      ¬ (orbitMap i ≠ (⟨1, by decide⟩ : Fin (Tag.rank .G2))) := by
    intro i
    have : ∀ x : Fin 2, (x ≠ 0 ↔ ¬ x ≠ 1) := by decide
    exact this _
  have e : ((ht v : ℤ) : ℝ) = ∑ i, (v i : ℝ) := by
    simp [ht]
  have e2 : ((height v : ℤ) : ℝ) = ((ht v : ℤ) : ℝ) := rfl
  rw [e2, e, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i => orbitMap i ≠ (⟨0, by decide⟩ : Fin (Tag.rank .G2))) (fun i => (v i : ℝ))]
  congr 1

theorem tw_raises_two {U : twistedGroup σ} (h0 : U ∈ Rad (σ := σ) ⟨0, by decide⟩)
    (h1 : U ∈ Rad (σ := σ) ⟨1, by decide⟩) : RaisesHt 2 (tM U - 1) := by
  have a0 := (rad_mem_labelRaising ⟨0, by decide⟩ h0).1
  have a1 := (rad_mem_labelRaising ⟨1, by decide⟩ h1).1
  have e : tM U - 1 = natMat d4 K ((((U : adjointGroup d4 K) : ModGL d4 K) :
      Module.End K (RootModule d4 K)) - 1) := by simp [tM]
  rw [e]
  refine raisesHt_of_labelRaises (m := 2) ?_
  intro a b hab
  have h0' := a0 a b (by simpa using hab)
  have h1' := a1 a b (by simpa using hab)
  have e2 : ∀ l : Label d4, gradeBy (Chev.htHom d4) l =
      wtOut ⟨0, by decide⟩ l + wtOut ⟨1, by decide⟩ l := fun l => by
    simp only [wtOut]
    exact (phiOut_add_phiOut _).symm
  rw [e2, e2]
  push_cast
  linarith

theorem orbitSum_neg' (α : Fin d4.rank → ℤ) :
    orbitSum orbitMap (-α) = -(orbitSum orbitMap α) := by
  funext j
  simp [orbitSum, Finset.sum_neg_distrib]

theorem negrad_mem_labelRaising (j : Fin (Tag.rank .G2)) {q : twistedGroup σ}
    (hq : q ∈ NegRad (σ := σ) j) :
    (((q : adjointGroup d4 K) : ModGL d4 K)) ∈
      labelRaisingSubgroup d4 K (gradeBy (-phiOut j)) 1 zero_le_one := by
  obtain ⟨j', hjj⟩ := exists_other j
  let ψ : twistedGroup σ →* ModGL d4 K := (adjointGroup d4 K).subtype.comp (twistedGroup σ).subtype
  have hle : NegRad (σ := σ) j ≤
      (labelRaisingSubgroup d4 K (gradeBy (-phiOut j)) 1 zero_le_one).comap ψ := by
    refine iSup₂_le fun β hβ => ?_
    intro x hx
    rw [mem_twistedRootGroup] at hx
    have hx1 := (Subgroup.mem_inf.1 hx).1
    have key : (⨆ α ∈ {α : Fin d4.rank → ℤ | IsRoot d4 α}, ⨆ (_ : ∃ c : ℕ, 0 < c ∧
        orbitSum orbitMap α = c • β), rootGroup (rootOperatorFamily d4) K α) ≤
        (labelRaisingSubgroup d4 K (gradeBy (-phiOut j)) 1 zero_le_one).comap (adjointGroup d4 K).subtype := by
      refine iSup₂_le fun α hα => iSup_le fun ⟨c, hc, he⟩ => ?_
      intro g hg
      refine rootGroup_raises_gen _ hα ?_ hg
      have hβ' : IsRoot .G2 (-β) := isRoot_neg_iff.2 hβ.1
      have hpos : 0 < ht (-β) := by
        have := hβ.2.1
        simp only [ht, Pi.neg_apply, Finset.sum_neg_distrib] at this ⊢
        omega
      have hne : -β ≠ Pi.single j 1 := fun h => hβ.2.2 (by have := congrArg Neg.neg h; simpa using this)
      have hα' : orbitSum orbitMap (-α) = c • (-β) := by
        rw [orbitSum_neg', he]; simp
      have := phiOut_fibre hjj hβ' hpos hne hc hα'
      simpa using this
    exact key hx1
  exact hle hq

theorem tw_lowers_two {V : twistedGroup σ} (h0 : V ∈ NegRad (σ := σ) ⟨0, by decide⟩)
    (h1 : V ∈ NegRad (σ := σ) ⟨1, by decide⟩) : LowersHt 2 (tM V - 1) := by
  have a0 := (negrad_mem_labelRaising ⟨0, by decide⟩ h0).1
  have a1 := (negrad_mem_labelRaising ⟨1, by decide⟩ h1).1
  have e : tM V - 1 = natMat d4 K ((((V : adjointGroup d4 K) : ModGL d4 K) :
      Module.End K (RootModule d4 K)) - 1) := by simp [tM]
  rw [e]
  refine lowersHt_of_labelRaises (m := 2) ?_
  intro a b hab
  have h0' := a0 a b (by simpa using hab)
  have h1' := a1 a b (by simpa using hab)
  have e2 : ∀ l : Label d4, gradeBy (-Chev.htHom d4) l =
      gradeBy (-phiOut ⟨0, by decide⟩) l + gradeBy (-phiOut ⟨1, by decide⟩) l := fun l => by
    simp only [gradeBy, AddMonoidHom.neg_apply]
    have := phiOut_add_phiOut (labelWt d4 l)
    have h5 : l.latticeWeight = labelWt d4 l := rfl
    rw [h5, ← this]; ring
  rw [e2, e2]
  push_cast
  linarith

end Levels2

/-- One `y_j(w)`-conjugation destroys the leading level of `U`. -/
theorem tw_lower_step [Finite K] (hq : 4 ≤ Nat.card (fixedField σ)) (hFr : ∀ c, σ c = c ^ Nat.card (fixedField σ))
    (hcard : Nat.card K = Nat.card (fixedField σ) ^ 3) {m : ℕ} (hm : 2 ≤ m)
    {U : twistedGroup σ} (hU : U ∈ Pos (σ := σ)) (hA : RaisesHt m (tM U - 1))
    (hne : ¬ RaisesHt (m + 1) (tM U - 1)) :
    ∃ (j : Fin (Tag.rank .G2)) (w : Apar σ j),
      ¬ RaisesHt m (tM (yy hσ j (-w) * U * yy hσ j w) - 1) :=
  tw_lower_step_core hσ hq hFr hcard hm hU hA hne

theorem tw_raise_step [Finite K] (hq : 4 ≤ Nat.card (fixedField σ)) (hFr : ∀ c, σ c = c ^ Nat.card (fixedField σ))
    (hcard : Nat.card K = Nat.card (fixedField σ) ^ 3) {m : ℕ} (hm : 2 ≤ m)
    {V : twistedGroup σ} (hV : V ∈ Neg (σ := σ)) (hA : LowersHt m (tM V - 1))
    (hne : ¬ LowersHt (m + 1) (tM V - 1)) :
    ∃ (j : Fin (Tag.rank .G2)) (w : Apar σ j),
      ¬ LowersHt m (tM (xx hσ j w * V * xx hσ j (-w)) - 1) := by exact tw_raise_step_main hσ hq hFr hcard hm hA hne

section Tor

open CFSG.ClassicalInvolution.G2D4Models CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
  CFSG.LieType.Chevalley CFSG.LieType.Steinberg.Adjoint CFSG.LieType.CurtisTits

theorem uSL_inj' {F : Type*} [Field F] {a b : F} (h : CFSG.LieType.Chevalley.uSL a = CFSG.LieType.Chevalley.uSL b) :
    a = b := by
  have := congrArg (fun M : CFSG.LieType.Chevalley.SL2 F => (M : Matrix (Fin 2) (Fin 2) F) 0 1) h
  simpa [CFSG.LieType.Chevalley.coe_uSL] using this

/-- A torus element acting trivially on both simple root groups is trivial. -/
theorem tor_trivial {T : twistedGroup σ} (hT : T ∈ Tor hσ)
    (h : ∀ (j : Fin (Tag.rank .G2)) (x : Apar σ j), T⁻¹ * xx hσ j x * T⁻¹⁻¹ = xx hσ j x) :
    T = 1 := by
  have hd : T ∈ (rootDiagUnitHom (τ := d4) (K := K)).range.comap (twistedIncl σ) := by
    have hle : Tor hσ ≤ (rootDiagUnitHom (τ := d4) (K := K)).range.comap (twistedIncl σ) :=
      iSup_le fun j => (Subgroup.closure_le _).2 (by
        rintro _ ⟨t, rfl⟩
        match j, t with
        | ⟨0, _⟩, t => exact ⟨_, (twistedIncl_slLong_HSL hσ t).symm⟩
        | ⟨1, _⟩, t => exact ⟨_, (twistedIncl_slShort_HSL hσ t).symm⟩)
    exact hle hT
  obtain ⟨b, hb⟩ := hd
  have hb' : twistedIncl σ T = rootDiagUnit d4 b := hb.symm
  obtain ⟨c1, c3, c0, c2⟩ := torus_compat hb'
  -- long root
  obtain ⟨s, hs, hconj⟩ := torus_conj_slLong hσ hb'
  obtain ⟨s', hs', hconj'⟩ := torus_conj_slShort hσ hb'
  have comm : ∀ (j : Fin (Tag.rank .G2)) (x : Apar σ j), T * xx hσ j x * T⁻¹ = xx hσ j x := by
    intro j x
    calc T * xx hσ j x * T⁻¹ = T * (T⁻¹ * xx hσ j x * T⁻¹⁻¹) * T⁻¹ := by rw [h j x]
      _ = xx hσ j x := by group
  -- long root
  have hs1 : s = 1 := by
    have e := comm ⟨0, by decide⟩ (1 : fixedField σ)
    change T * slLong σ hσ (uSL (1 : fixedField σ)) * T⁻¹ = slLong σ hσ (uSL (1 : fixedField σ)) at e
    rw [hconj, glConjSL_diag_uSL] at e
    have := uSL_inj' (slLong_injective hσ e)
    exact Units.ext (by simpa using this)
  have hs1' : s' = 1 := by
    have e := comm ⟨1, by decide⟩ (1 : K)
    change T * slShort σ hσ (uSL (1 : K)) * T⁻¹ = slShort σ hσ (uSL (1 : K)) at e
    rw [hconj', glConjSL_diag_uSL] at e
    have := uSL_inj' (slShort_injective hσ e)
    exact Units.ext (by simpa using this)
  have b2 : b (nd 2) = 1 := Units.ext (by rw [← hs]; subst hs1; simp)
  have b0 : b (nd 0) = 1 := Units.ext (by rw [← hs']; subst hs1'; simp)
  have b1 : b (nd 1) = 1 := Units.ext (by rw [c1, b0]; simp)
  have b3 : b (nd 3) = 1 := Units.ext (by rw [c3, b1]; simp)
  have hb1 : b = 1 := by
    funext i
    fin_cases i
    · exact b0
    · exact b1
    · exact b2
    · exact b3
  apply twistedIncl_injective σ
  rw [hb', hb1, map_one]
  exact Units.ext rootDiag_one

end Tor

section Assembly

variable {bad : Fin (Tag.rank .G2) → Fin (Tag.rank .G2) → ℕ}

/-- Some conjugate is a cell element with a nonzero simple coordinate. -/
@[expose] def GoalT (hσ : ∀ c, σ (σ (σ c)) = c) (bad : Fin (Tag.rank .G2) → Fin (Tag.rank .G2) → ℕ)
    (g : twistedGroup σ) : Prop :=
  ∃ kk V' T' U' : twistedGroup σ, ∃ k : Fin (Tag.rank .G2),
    kk * g * kk⁻¹ = V' * T' * U' ∧ V' ∈ Neg (σ := σ) ∧ T' ∈ Tor hσ ∧ U' ∈ Pos (σ := σ) ∧
      ∃ b : Apar σ k, b ≠ 0 ∧ (d4tCore hσ bad).Coord k U' b

theorem GoalT.conj {g kk : twistedGroup σ} (h : GoalT hσ bad (kk * g * kk⁻¹)) : GoalT hσ bad g := by
  obtain ⟨k2, V', T', U', k, e, hV, hT, hU, b, hb, hC⟩ := h
  refine ⟨k2 * kk, V', T', U', k, ?_, hV, hT, hU, b, hb, hC⟩
  rw [← e]; group

theorem apar_card [Finite K] (hq : 4 ≤ Nat.card (fixedField σ)) (j : Fin (Tag.rank .G2)) :
    3 < Nat.card (Apar σ j) := by
  rcases j with ⟨_ | _ | n, hj⟩
  · exact lt_of_lt_of_le (by norm_num) hq
  · refine lt_of_lt_of_le (by norm_num) (hq.trans ?_)
    exact Nat.card_le_card_of_injective (fun a : fixedField σ => (a : K)) Subtype.val_injective
  · have : Tag.rank .G2 = 2 := rfl
    omega

theorem yy_neg' (j) (a : Apar σ j) : yy hσ j (-a) = (yy hσ j a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← yy_add, neg_add_cancel, yy_zero]

theorem xx_neg' (j) (a : Apar σ j) : xx hσ j (-a) = (xx hσ j a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← xx_add, neg_add_cancel, xx_zero]

/-- Lowering loop: `U ∈ U⁺`, `V ∈ U⁻`, torus part `1`. -/
theorem lower_goal [Finite K] (hq : 4 ≤ Nat.card (fixedField σ)) (hFr : ∀ c, σ c = c ^ Nat.card (fixedField σ))
    (hcard : Nat.card K = Nat.card (fixedField σ) ^ 3) :
    ∀ (m : ℕ) (V U : twistedGroup σ), V ∈ Neg (σ := σ) → U ∈ Pos (σ := σ) →
      RaisesHt m (tM U - 1) → ¬ RaisesHt (m + 1) (tM U - 1) → 1 ≤ m →
      GoalT hσ bad (V * 1 * U) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro V U hV hU hA hne hm
  by_cases hex : ∃ j : Fin (Tag.rank .G2), ∃ (c : Apar σ j) (n' : twistedGroup σ),
      n' ∈ NegRad (σ := σ) j ∧ ∃ (b : Apar σ j) (q : twistedGroup σ), q ∈ Rad (σ := σ) j ∧
      V = yy hσ j c * n' ∧ U = q * xx hσ j b ∧ (b ≠ 0 ∨ c ≠ 0)
  · obtain ⟨j, c, n', hn', b, q, hq', hVd, hUd, hnz⟩ := hex
    obtain ⟨kk, V', T', U', e, hV', hT', hU', b', hb', hC⟩ := nondeg_fix (C := d4tCore hσ bad) j
      (apar_card hq j) (V := V) (T := 1) (U := U) (n' := n') (q := q) (c := c) (b := b)
      (Subgroup.one_mem _) hn' hVd hq' hUd 1 (fun x => by simp)
      (by
        rintro ⟨h1, h2, -⟩
        rcases hnz with h | h
        · exact h h1
        · exact h h2) hU
    refine ⟨kk, V', T', U', j, ?_, hV', hT', hU', b', hb', hC⟩
    simpa using e
  · push Not at hex
    have h0 : ∀ j, U ∈ Rad (σ := σ) j := by
      intro j
      obtain ⟨q, hq', b, hb⟩ := FieldsB.pos_decomp hσ j hU
      obtain ⟨c, n', hn', hc⟩ := FieldsB.neg_decomp hσ j hV
      have h := (hex j c n' hn' b q hq' hc hb).1
      rw [hb, h, xx_zero, mul_one]
      exact hq'
    have hr2 := tw_raises_two (h0 ⟨0, by decide⟩) (h0 ⟨1, by decide⟩)
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have : m = 1 := by omega
      subst this
      exact hne hr2
    obtain ⟨j, w, hw⟩ := tw_lower_step hσ hq hFr hcard hm2 hU hA hne
    set u := yy hσ j (-w) with hu
    have hu1 : u ∈ Levi hσ j := yy_mem_levi hσ j _
    have hUr : u * U * u⁻¹ ∈ Rad (σ := σ) j := A.conj_rad hσ j hu1 (h0 j)
    have hU' : u * U * u⁻¹ ∈ Pos (σ := σ) := A.rad_le_pos j hUr
    have hV' : u * V * u⁻¹ ∈ Neg (σ := σ) :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (A.yy_mem_neg hσ j _) hV) (inv_mem (A.yy_mem_neg hσ j _))
    have hinv : u⁻¹ = yy hσ j w := by rw [hu, yy_neg', inv_inv]
    have hw' : ¬ RaisesHt m (tM (u * U * u⁻¹) - 1) := by rw [hinv]; exact hw
    obtain ⟨m', hm'1, hm'm, hA', hne'⟩ := exists_exact_level (tw_raises_one hU') m hw'
    have hG := ih m' hm'm (u * V * u⁻¹) (u * U * u⁻¹) hV' hU' hA' hne' hm'1
    refine GoalT.conj hσ (kk := u) ?_
    have : u * (V * 1 * U) * u⁻¹ = (u * V * u⁻¹) * 1 * (u * U * u⁻¹) := by group
    rw [this]; exact hG

/-- Raising loop: `U = 1`, torus part `1`. -/
theorem raise_goal [Finite K] (hq : 4 ≤ Nat.card (fixedField σ)) (hFr : ∀ c, σ c = c ^ Nat.card (fixedField σ))
    (hcard : Nat.card K = Nat.card (fixedField σ) ^ 3) :
    ∀ (m : ℕ) (V : twistedGroup σ), V ∈ Neg (σ := σ) →
      LowersHt m (tM V - 1) → ¬ LowersHt (m + 1) (tM V - 1) → 1 ≤ m →
      GoalT hσ bad (V * 1 * 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro V hV hA hne hm
  by_cases hex : ∃ j : Fin (Tag.rank .G2), ∃ (c : Apar σ j) (n' : twistedGroup σ),
      n' ∈ NegRad (σ := σ) j ∧ V = yy hσ j c * n' ∧ c ≠ 0
  · obtain ⟨j, c, n', hn', hVd, hc⟩ := hex
    obtain ⟨kk, V', T', U', e, hV', hT', hU', b', hb', hC⟩ := nondeg_fix (C := d4tCore hσ bad) j
      (apar_card hq j) (V := V) (T := 1) (U := 1) (n' := n') (q := 1) (c := c) (b := 0)
      (Subgroup.one_mem _) hn' hVd (Subgroup.one_mem _) (by show (1 : twistedGroup σ) = 1 * xx hσ j 0; rw [xx_zero, mul_one]) 1
      (fun x => by simp)
      (by
        rintro ⟨-, h2, -⟩
        exact hc h2) (Subgroup.one_mem _)
    refine ⟨kk, V', T', U', j, ?_, hV', hT', hU', b', hb', hC⟩
    simpa using e
  · push Not at hex
    have h0 : ∀ j, V ∈ NegRad (σ := σ) j := by
      intro j
      obtain ⟨c, n', hn', hc⟩ := FieldsB.neg_decomp hσ j hV
      have h := hex j c n' hn' hc
      rw [hc, h, yy_zero, one_mul]
      exact hn'
    have hl2 := tw_lowers_two (h0 ⟨0, by decide⟩) (h0 ⟨1, by decide⟩)
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have : m = 1 := by omega
      subst this
      exact hne hl2
    obtain ⟨j, w, hw⟩ := tw_raise_step hσ hq hFr hcard hm2 hV hA hne
    set u := xx hσ j w with hu
    have hu1 : u ∈ Levi hσ j := xx_mem_levi hσ j _
    have hVr : u * V * u⁻¹ ∈ NegRad (σ := σ) j := A.conj_negrad hσ j hu1 (h0 j)
    have hV' : u * V * u⁻¹ ∈ Neg (σ := σ) := A.negrad_le_neg j hVr
    have hinv : u⁻¹ = xx hσ j (-w) := by rw [hu, xx_neg']
    have hw' : ¬ LowersHt m (tM (u * V * u⁻¹) - 1) := by rw [hinv]; exact hw
    obtain ⟨m', hm'1, hm'm, hA', hne'⟩ := exists_exact_level_low (tw_lowers_one hV') m hw'
    have hG := ih m' hm'm (u * V * u⁻¹) hV' hA' hne' hm'1
    refine GoalT.conj hσ (kk := u) ?_
    have : u * (V * 1 * 1) * u⁻¹ = (u * V * u⁻¹) * 1 * 1 := by group
    rw [this]; exact hG

theorem coe_ne_one {U : twistedGroup σ} (hU : U ≠ 1) :
    (((U : adjointGroup d4 K) : ModGL d4 K)) ≠ 1 := fun h =>
  hU (Subtype.ext (Subtype.ext h))

theorem tM_one_ne {U : twistedGroup σ} (hU : U ≠ 1) :
    ∃ n : ℕ, ¬ RaisesHt n (tM U - 1) :=
  exists_not_raises (coe_ne_one hU)

theorem tM_one_ne' {U : twistedGroup σ} (hU : U ≠ 1) :
    ∃ n : ℕ, ¬ LowersHt n (tM U - 1) :=
  exists_not_lowers (coe_ne_one hU)

/-- **(B) Base case.** -/
theorem d4t_base_main [Finite K] (hq : 4 ≤ Nat.card (fixedField σ)) (hFr : ∀ c, σ c = c ^ Nat.card (fixedField σ))
    (hcard : Nat.card K = Nat.card (fixedField σ) ^ 3) {V T U : twistedGroup σ}
    (hV : V ∈ Neg (σ := σ)) (hT : T ∈ Tor hσ) (hU : U ∈ Pos (σ := σ))
    (hg : V * T * U ∉ Subgroup.center (twistedGroup σ)) :
    ∃ kk : twistedGroup σ, ∃ V' T' U' : twistedGroup σ, ∃ k : Fin (Tag.rank .G2),
      kk * (V * T * U) * kk⁻¹ = V' * T' * U' ∧ V' ∈ Neg (σ := σ) ∧ T' ∈ Tor hσ ∧
      U' ∈ Pos (σ := σ) ∧ ∃ b : Apar σ k, b ≠ 0 ∧ (d4tCore hσ bad).Coord k U' b := by
  by_cases hex : ∃ j : Fin (Tag.rank .G2), ∃ (c : Apar σ j) (n' : twistedGroup σ),
      n' ∈ NegRad (σ := σ) j ∧ ∃ (b : Apar σ j) (q : twistedGroup σ), q ∈ Rad (σ := σ) j ∧
      ∃ ε' : (Apar σ j)ˣ, V = yy hσ j c * n' ∧ U = q * xx hσ j b ∧
        (∀ x, T⁻¹ * xx hσ j x * T⁻¹⁻¹ = xx hσ j ((ε' : Apar σ j) * x)) ∧
        ¬ (b = 0 ∧ c = 0 ∧ (ε' : Apar σ j) = 1)
  · obtain ⟨j, c, n', hn', b, q, hq', ε', hVd, hUd, hε', hnd⟩ := hex
    obtain ⟨kk, V', T', U', e, hV', hT', hU', b', hb', hC⟩ := nondeg_fix (C := d4tCore hσ bad) j
      (apar_card hq j) hT hn' hVd hq' hUd ε' hε' hnd hU
    exact ⟨kk, V', T', U', j, e, hV', hT', hU', b', hb', hC⟩
  · push Not at hex
    have hdeg : ∀ j : Fin (Tag.rank .G2), U ∈ Rad (σ := σ) j ∧ V ∈ NegRad (σ := σ) j ∧
        ∀ x, T⁻¹ * xx hσ j x * T⁻¹⁻¹ = xx hσ j x := by
      intro j
      obtain ⟨q, hq', b, hb⟩ := FieldsB.pos_decomp hσ j hU
      obtain ⟨c, n', hn', hc⟩ := FieldsB.neg_decomp hσ j hV
      obtain ⟨ε', hε'⟩ := (FieldsB.tor_conj hσ j (inv_mem hT)).1
      have h := hex j c n' hn' b q hq' ε' hc hb hε'
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨?_, ?_, fun x => ?_⟩
      · rw [hb, h1, xx_zero, mul_one]; exact hq'
      · rw [hc, h2, yy_zero, one_mul]; exact hn'
      · rw [hε' x, h3, one_mul]
    have hT1 : T = 1 := tor_trivial hσ hT (fun j x => (hdeg j).2.2 x)
    subst hT1
    have hU0 := fun j => (hdeg j).1
    have hV0 := fun j => (hdeg j).2.1
    by_cases hU1 : U = 1
    · by_cases hV1 : V = 1
      · exfalso; apply hg; rw [hU1, hV1]; simp
      · obtain ⟨n, hn⟩ := tM_one_ne' hV1
        obtain ⟨m, hm1, -, hA, hne'⟩ := exists_exact_level_low (tw_lowers_one hV) n hn
        have := raise_goal hσ (bad := bad) hq hFr hcard m V hV hA hne' hm1
        rw [hU1]
        exact this
    · obtain ⟨n, hn⟩ := tM_one_ne hU1
      obtain ⟨m, hm1, -, hA, hne'⟩ := exists_exact_level (tw_raises_one hU) n hn
      exact lower_goal hσ (bad := bad) hq hFr hcard m V U hV hU hA hne' hm1

end Assembly

end CFSG.LeanEval.Ore.TrialityD4Core
