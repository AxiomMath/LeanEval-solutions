module

public import LeanEval.Ore.Lie.TwistedE6.G.BaseRaise
public import LeanEval.Ore.Lie.TwistedE6.G.BaseLowerXfer
public import LeanEval.Ore.Lie.TwistedE6.G.BaseLowerPoly

/-!
# ²E₆ base case, lower step (`tw_lower_step`)

Mirror of `BaseRaise` (³D₄ `tw_lower_step_core`): one `y_j(w)`-conjugation destroys the leading raising
level of `U ∈ Pos`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6 CFSG.LeanEval.Ore.Chev
  CFSG.LeanEval.Ore.GaussAbstract CFSG.ClassicalInvolution.ModelFacts CFSG.TauCetiBridge.BigCell
  CFSG.LieType.Steinberg.Isogeny CFSG.LieType.Universal Polynomial

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem tM_yy0 (hθ : ∀ c, θ (θ c) = c) (w : k) :
    tM (yy hθ ⟨0, by decide⟩ w) = Ymat (τ := E6t) (nd 0) w * Ymat (τ := E6t) (nd 5) (θ w) := by
  have := e6IsoFixed_slOrbit_lower hθ (a := nd 0) (b := nd 5) (Or.inr ⟨rfl, rfl⟩) w
  change tM (slOrbitHom θ hθ (a := nd 0) (b := nd 5) (Or.inr ⟨rfl, rfl⟩) (vSL w)) = _
  rw [tM_xUnit_eq this]
  unfold Ymat
  rw [Units.val_mul]
  exact map_mul (natMat Tag.E6 k) _ _

theorem tM_yy1 (hθ : ∀ c, θ (θ c) = c) (w : k) :
    tM (yy hθ ⟨1, by decide⟩ w) = Ymat (τ := E6t) (nd 2) w * Ymat (τ := E6t) (nd 4) (θ w) := by
  have := e6IsoFixed_slOrbit_lower hθ (a := nd 2) (b := nd 4) (Or.inl ⟨rfl, rfl⟩) w
  change tM (slOrbitHom θ hθ (a := nd 2) (b := nd 4) (Or.inl ⟨rfl, rfl⟩) (vSL w)) = _
  rw [tM_xUnit_eq this]
  unfold Ymat
  rw [Units.val_mul]
  exact map_mul (natMat Tag.E6 k) _ _

theorem tM_yy2 (hθ : ∀ c, θ (θ c) = c) (w : ↥(fixedFieldE6 θ)) :
    tM (yy hθ ⟨2, by decide⟩ w) = Ymat (τ := E6t) (nd 3) (w : k) := by
  have := e6IsoFixed_slFixed_lower (θ := θ) (a := nd 3) (by decide) w
  change tM (slFixedHom θ (a := nd 3) (by decide) (vSL w)) = _
  rw [tM_xUnit_eq this]
  rfl

theorem tM_yy3 (hθ : ∀ c, θ (θ c) = c) (w : ↥(fixedFieldE6 θ)) :
    tM (yy hθ ⟨3, by decide⟩ w) = Ymat (τ := E6t) (nd 1) (w : k) := by
  have := e6IsoFixed_slFixed_lower (θ := θ) (a := nd 1) (by decide) w
  change tM (slFixedHom θ (a := nd 1) (by decide) (vSL w)) = _
  rw [tM_xUnit_eq this]
  rfl

theorem tM_yy_neg_mul (j : Fin (Tag.rank .F4)) (w : Apar θ j) :
    tM (yy hθ j (-w)) * tM (yy hθ j w) = 1 := by
  rw [← tM_mul, ← yy_add, neg_add_cancel, yy_zero, tM_one]

/-- fixed node: a good parameter in `F_q` -/
theorem fixed_entry_lower (hq : 5 ≤ Nat.card (fixedFieldE6 θ)) (a : Fin E6t.rank)
    (A : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) k) (r c : Fin (nLab E6t))
    (hcomm : (A * Fmat E6t k a - Fmat E6t k a * A) r c ≠ 0) :
    ∃ w : ↥(fixedFieldE6 θ),
      (Ymat (τ := E6t) a (-(w : k)) * A * Ymat a (w : k)) r c ≠ 0 := by
  classical
  obtain ⟨R, hRd, hRev, hR0, hR1⟩ := y_conj_matrix_poly a A r c
  have hRne : R ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hR1
    exact hcomm hR1.symm
  have hdeg4 : R.natDegree ≤ 4 := by
    have := polySup_le_two (τ := E6t) (by decide)
    omega
  have hex : ∃ w : ↥(fixedFieldE6 θ), R.eval (w : k) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective (fun w : ↥(fixedFieldE6 θ) =>
        (⟨(w : k), Multiset.mem_toFinset.2 ((mem_roots hRne).2 (hcon w))⟩ : R.roots.toFinset)) :=
      fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)
    have h1 := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_eq_fintype_card (α := R.roots.toFinset), Fintype.card_coe] at h1
    have h4 : R.roots.toFinset.card ≤ 4 :=
      (Multiset.toFinset_card_le _).trans ((card_roots' R).trans hdeg4)
    omega
  obtain ⟨w, hw⟩ := hex
  exact ⟨w, by rw [hRev]; exact hw⟩

/-- pair node: a good parameter in `k` -/
theorem pair_entry_lower (q : ℕ) (hq : 5 ≤ q) (hFr : ∀ c, θ c = c ^ q) (hcard : Nat.card k = q ^ 2)
    (a b j0 : Fin E6t.rank) (hj0 : j0 = a ∨ j0 = b)
    (A : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) k) (r c : Fin (nLab E6t))
    (hcomm : (A * Fmat E6t k j0 - Fmat E6t k j0 * A) r c ≠ 0) :
    ∃ w : k, ((Ymat (τ := E6t) a (-w) * Ymat b (-θ w)) * A * (Ymat a w * Ymat b (θ w))) r c ≠ 0 := by
  have hK : 5 ≤ Nat.card k := by rw [hcard]; nlinarith
  have hQ := P2poly_ne_zero hK a b j0 hj0 A r c hcomm
  obtain ⟨w, hw⟩ := exists_notMem_bad_pair (θ := θ) q hq hFr hcard _ hQ (degreeOf_P2poly a b A r c)
  refine ⟨w, ?_⟩
  rw [eval_P2poly] at hw
  simpa using hw

theorem not_raises_of_entry {m : ℕ} (M : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) k)
    (r c : Fin (nLab E6t)) (hsh : wtF E6t r + 1 = wtF E6t c + m) (h : M r c ≠ 0) :
    ¬ RaisesHt m M := by
  intro hL
  have := hL r c h
  omega

theorem tM_conj_lpair0 (U : fixedGroup k θ) (w : k) :
    tM (yy hθ ⟨0, by decide⟩ (-w) * U * yy hθ ⟨0, by decide⟩ w) - 1 =
      (Ymat (τ := E6t) (nd 0) (-w) * Ymat (τ := E6t) (nd 5) (-θ w)) * (tM U - 1) *
        (Ymat (τ := E6t) (nd 0) w * Ymat (τ := E6t) (nd 5) (θ w)) := by
  refine (tM_conj_sub (yy hθ ⟨0, by decide⟩ (-w)) (yy hθ ⟨0, by decide⟩ w) U
    (tM_yy_neg_mul hθ ⟨0, by decide⟩ w)).trans ?_
  rw [tM_yy0 hθ w, tM_yy0 hθ (-w), map_neg]

theorem tM_conj_lpair1 (U : fixedGroup k θ) (w : k) :
    tM (yy hθ ⟨1, by decide⟩ (-w) * U * yy hθ ⟨1, by decide⟩ w) - 1 =
      (Ymat (τ := E6t) (nd 2) (-w) * Ymat (τ := E6t) (nd 4) (-θ w)) * (tM U - 1) *
        (Ymat (τ := E6t) (nd 2) w * Ymat (τ := E6t) (nd 4) (θ w)) := by
  refine (tM_conj_sub (yy hθ ⟨1, by decide⟩ (-w)) (yy hθ ⟨1, by decide⟩ w) U
    (tM_yy_neg_mul hθ ⟨1, by decide⟩ w)).trans ?_
  rw [tM_yy1 hθ w, tM_yy1 hθ (-w), map_neg]

theorem tM_conj_lfixed2 (U : fixedGroup k θ) (w : ↥(fixedFieldE6 θ)) :
    tM (yy hθ ⟨2, by decide⟩ (-w) * U * yy hθ ⟨2, by decide⟩ w) - 1 =
      Ymat (τ := E6t) (nd 3) (-(w : k)) * (tM U - 1) * Ymat (τ := E6t) (nd 3) (w : k) := by
  refine (tM_conj_sub (yy hθ ⟨2, by decide⟩ (-w)) (yy hθ ⟨2, by decide⟩ w) U
    (tM_yy_neg_mul hθ ⟨2, by decide⟩ w)).trans ?_
  rw [tM_yy2 hθ w, tM_yy2 hθ (-w)]
  rfl

theorem tM_conj_lfixed3 (U : fixedGroup k θ) (w : ↥(fixedFieldE6 θ)) :
    tM (yy hθ ⟨3, by decide⟩ (-w) * U * yy hθ ⟨3, by decide⟩ w) - 1 =
      Ymat (τ := E6t) (nd 1) (-(w : k)) * (tM U - 1) * Ymat (τ := E6t) (nd 1) (w : k) := by
  refine (tM_conj_sub (yy hθ ⟨3, by decide⟩ (-w)) (yy hθ ⟨3, by decide⟩ w) U
    (tM_yy_neg_mul hθ ⟨3, by decide⟩ w)).trans ?_
  rw [tM_yy3 hθ w, tM_yy3 hθ (-w)]
  rfl

/-- One `y_j(w)`-conjugation destroys the leading level of `U` (no `Pos` hypothesis needed). -/
theorem tw_lower_step_main (hq : 5 ≤ Nat.card (fixedFieldE6 θ))
    (hFr : ∀ c, θ c = c ^ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2) {m : ℕ} (hm : 2 ≤ m)
    {U : fixedGroup k θ} (hA : RaisesHt m (tM U - 1))
    (hne : ¬ RaisesHt (m + 1) (tM U - 1)) :
    ∃ (j : Fin (Tag.rank .F4)) (w : Apar θ j),
      ¬ RaisesHt m (tM (yy hθ j (-w) * U * yy hθ j w) - 1) := by
  have hU : UnitStr E6t k := unitStr_simplyLaced (Or.inr (Or.inl rfl)) k
  have hA' : RaisesHt (τ := E6t) m (tM U - 1) := hA
  have hne' : ¬ RaisesHt (τ := E6t) (m + 1) (tM U - 1) := hne
  have hent : ∃ r c, wtF E6t r = wtF E6t c + m ∧ (tM U - 1) r c ≠ 0 := by
    unfold RaisesHt at hne'
    push Not at hne'
    obtain ⟨a, c, hac, hlt⟩ := hne'
    refine ⟨a, c, ?_, hac⟩
    have := hA' a c hac
    push_cast at hlt this
    omega
  obtain ⟨j0, r, c, hsh, hcomm⟩ := lower_exists_j hU (by omega) (tM U - 1) hA' hent
  have hsh' : wtF E6t r + 1 = wtF E6t c + m := hsh
  rcases fin6_cases j0 with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, hw⟩ := pair_entry_lower (θ := θ) _ hq hFr hcard (nd 0) (nd 5) (nd 0) (Or.inl rfl)
      (tM U - 1) r c hcomm
    refine ⟨⟨0, by decide⟩, w, ?_⟩
    refine not_raises_of_entry _ r c hsh' fun h0 => hw ?_
    have e := congrFun (congrFun (tM_conj_lpair0 hθ U w) r) c
    simpa [Matrix.mul_assoc] using e.symm.trans h0
  · obtain ⟨w, hw⟩ := fixed_entry_lower hq (nd 1) (tM U - 1) r c hcomm
    refine ⟨⟨3, by decide⟩, w, ?_⟩
    refine not_raises_of_entry _ r c hsh' fun h0 => hw ?_
    have e := congrFun (congrFun (tM_conj_lfixed3 hθ U w) r) c
    exact e.symm.trans h0
  · obtain ⟨w, hw⟩ := pair_entry_lower (θ := θ) _ hq hFr hcard (nd 2) (nd 4) (nd 2) (Or.inl rfl)
      (tM U - 1) r c hcomm
    refine ⟨⟨1, by decide⟩, w, ?_⟩
    refine not_raises_of_entry _ r c hsh' fun h0 => hw ?_
    have e := congrFun (congrFun (tM_conj_lpair1 hθ U w) r) c
    simpa [Matrix.mul_assoc] using e.symm.trans h0
  · obtain ⟨w, hw⟩ := fixed_entry_lower hq (nd 3) (tM U - 1) r c hcomm
    refine ⟨⟨2, by decide⟩, w, ?_⟩
    refine not_raises_of_entry _ r c hsh' fun h0 => hw ?_
    have e := congrFun (congrFun (tM_conj_lfixed2 hθ U w) r) c
    exact e.symm.trans h0
  · obtain ⟨w, hw⟩ := pair_entry_lower (θ := θ) _ hq hFr hcard (nd 2) (nd 4) (nd 4) (Or.inr rfl)
      (tM U - 1) r c hcomm
    refine ⟨⟨1, by decide⟩, w, ?_⟩
    refine not_raises_of_entry _ r c hsh' fun h0 => hw ?_
    have e := congrFun (congrFun (tM_conj_lpair1 hθ U w) r) c
    simpa [Matrix.mul_assoc] using e.symm.trans h0
  · obtain ⟨w, hw⟩ := pair_entry_lower (θ := θ) _ hq hFr hcard (nd 0) (nd 5) (nd 5) (Or.inr rfl)
      (tM U - 1) r c hcomm
    refine ⟨⟨0, by decide⟩, w, ?_⟩
    refine not_raises_of_entry _ r c hsh' fun h0 => hw ?_
    have e := congrFun (congrFun (tM_conj_lpair0 hθ U w) r) c
    simpa [Matrix.mul_assoc] using e.symm.trans h0

end CFSG.LeanEval.Ore.TwistedE6Core
