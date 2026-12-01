module

public import LeanEval.Ore.Lie.TwistedE6.G.BaseAd0
public import LeanEval.Ore.Lie.TwistedE6.G.BaseRaiseXfer
public import LeanEval.Ore.Lie.TwistedE6.G.BaseRaisePoly
public import LeanEval.Ore.Lie.F4.GaussH2Lvl
public import LeanEval.Ore.Lie.F4.GaussH2Str

/-!
# ²E₆ base case, raise step (`tw_raise_step`)

Mirror of ³D₄ `tw_raise_step_main`: one `x_j(w)`-conjugation destroys the leading lowering level
of `V ∈ Neg`.  The root `j0` supplied by `raise_exists_j` lies in the `E₆` orbit of a relative node:
a fixed node (`nd 3`, `nd 1`, parameter in `F_q`, univariate polynomial of degree `≤ 4`) or a pair
(`{nd 0, nd 5}`, `{nd 2, nd 4}`, parameter in `k`, polynomial in `(w, θ w)`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6 CFSG.LeanEval.Ore.Chev
  CFSG.LeanEval.Ore.GaussAbstract CFSG.ClassicalInvolution.ModelFacts CFSG.TauCetiBridge.BigCell
  CFSG.LieType.Steinberg.Isogeny CFSG.LieType.Universal Polynomial

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem tM_xUnit_eq {g : fixedGroup k θ} {u : ModGL TwistTag.E6.tag k}
    (h : (e6IsogenyFixed θ g : ModGL TwistTag.E6.tag k) = u) :
    tM g = natMat TwistTag.E6.tag k (u : Module.End k (RootModule TwistTag.E6.tag k)) := by
  unfold tM; rw [h]

theorem tM_xx0 (hθ : ∀ c, θ (θ c) = c) (w : k) :
    tM (xx hθ ⟨0, by decide⟩ w) = Xmat (τ := E6t) (nd 0) w * Xmat (τ := E6t) (nd 5) (θ w) := by
  have := e6IsoFixed_slOrbit hθ (a := nd 0) (b := nd 5) (Or.inr ⟨rfl, rfl⟩) w
  change tM (slOrbitHom θ hθ (a := nd 0) (b := nd 5) (Or.inr ⟨rfl, rfl⟩) (uSL w)) = _
  rw [tM_xUnit_eq this]
  unfold Xmat
  rw [Units.val_mul]
  exact map_mul (natMat Tag.E6 k) _ _

theorem tM_xx1 (hθ : ∀ c, θ (θ c) = c) (w : k) :
    tM (xx hθ ⟨1, by decide⟩ w) = Xmat (τ := E6t) (nd 2) w * Xmat (τ := E6t) (nd 4) (θ w) := by
  have := e6IsoFixed_slOrbit hθ (a := nd 2) (b := nd 4) (Or.inl ⟨rfl, rfl⟩) w
  change tM (slOrbitHom θ hθ (a := nd 2) (b := nd 4) (Or.inl ⟨rfl, rfl⟩) (uSL w)) = _
  rw [tM_xUnit_eq this]
  unfold Xmat
  rw [Units.val_mul]
  exact map_mul (natMat Tag.E6 k) _ _

theorem tM_xx2 (hθ : ∀ c, θ (θ c) = c) (w : ↥(fixedFieldE6 θ)) :
    tM (xx hθ ⟨2, by decide⟩ w) = Xmat (τ := E6t) (nd 3) (w : k) := by
  have := e6IsoFixed_slFixed (θ := θ) (a := nd 3) (by decide) w
  change tM (slFixedHom θ (a := nd 3) (by decide) (uSL w)) = _
  rw [tM_xUnit_eq this]
  rfl

theorem tM_xx3 (hθ : ∀ c, θ (θ c) = c) (w : ↥(fixedFieldE6 θ)) :
    tM (xx hθ ⟨3, by decide⟩ w) = Xmat (τ := E6t) (nd 1) (w : k) := by
  have := e6IsoFixed_slFixed (θ := θ) (a := nd 1) (by decide) w
  change tM (slFixedHom θ (a := nd 1) (by decide) (uSL w)) = _
  rw [tM_xUnit_eq this]
  rfl

theorem tM_conj_sub (a b V : fixedGroup k θ) (hab : tM a * tM b = 1) :
    tM (a * V * b) - 1 = tM a * (tM V - 1) * tM b := by
  rw [tM_mul, tM_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hab]

theorem tM_xx_mul_neg (j : Fin (Tag.rank .F4)) (w : Apar θ j) :
    tM (xx hθ j w) * tM (xx hθ j (-w)) = 1 := by
  rw [← tM_mul, ← xx_add, add_neg_cancel, xx_zero, tM_one]

/-- fixed node: a good parameter in `F_q` -/
theorem fixed_entry (hq : 5 ≤ Nat.card (fixedFieldE6 θ)) (a : Fin E6t.rank)
    (A : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) k) (r c : Fin (nLab E6t))
    (hcomm : (Emat E6t k a * A - A * Emat E6t k a) r c ≠ 0) :
    ∃ w : ↥(fixedFieldE6 θ),
      (Xmat (τ := E6t) a (w : k) * A * Xmat a (-(w : k))) r c ≠ 0 := by
  classical
  obtain ⟨R, hRd, hRev, hR0, hR1⟩ := x_conj_matrix_poly a A r c
  have hRne : R ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hR1
    exact hcomm hR1.symm
  have hdeg4 : R.natDegree ≤ 4 := by
    have := polySupX_le_two (τ := E6t) (by decide)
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
theorem pair_entry (q : ℕ) (hq : 5 ≤ q) (hFr : ∀ c, θ c = c ^ q) (hcard : Nat.card k = q ^ 2)
    (a b j0 : Fin E6t.rank) (hj0 : j0 = a ∨ j0 = b)
    (A : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) k) (r c : Fin (nLab E6t))
    (hcomm : (Emat E6t k j0 * A - A * Emat E6t k j0) r c ≠ 0) :
    ∃ w : k, ((Xmat (τ := E6t) a w * Xmat b (θ w)) * A * (Xmat a (-w) * Xmat b (-θ w))) r c ≠ 0 := by
  have hK : 5 ≤ Nat.card k := by rw [hcard]; nlinarith
  have hQ := Q2poly_ne_zero hK a b j0 hj0 A r c hcomm
  obtain ⟨w, hw⟩ := exists_notMem_bad_pair (θ := θ) q hq hFr hcard _ hQ (degreeOf_Q2poly a b A r c)
  refine ⟨w, ?_⟩
  rw [eval_Q2poly] at hw
  simpa using hw

theorem not_lowers_of_entry {m : ℕ} (M : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) k)
    (r c : Fin (nLab E6t)) (hsh : wtF E6t r + m = wtF E6t c + 1) (h : M r c ≠ 0) :
    ¬ LowersHt m M := by
  intro hL
  have := hL r c h
  omega

theorem tM_conj_pair0 (V : fixedGroup k θ) (w : k) :
    tM (xx hθ ⟨0, by decide⟩ w * V * xx hθ ⟨0, by decide⟩ (-w)) - 1 =
      (Xmat (τ := E6t) (nd 0) w * Xmat (τ := E6t) (nd 5) (θ w)) * (tM V - 1) *
        (Xmat (τ := E6t) (nd 0) (-w) * Xmat (τ := E6t) (nd 5) (-θ w)) := by
  refine (tM_conj_sub (xx hθ ⟨0, by decide⟩ w) (xx hθ ⟨0, by decide⟩ (-w)) V
    (tM_xx_mul_neg hθ ⟨0, by decide⟩ w)).trans ?_
  rw [tM_xx0 hθ w, tM_xx0 hθ (-w), map_neg]

theorem tM_conj_pair1 (V : fixedGroup k θ) (w : k) :
    tM (xx hθ ⟨1, by decide⟩ w * V * xx hθ ⟨1, by decide⟩ (-w)) - 1 =
      (Xmat (τ := E6t) (nd 2) w * Xmat (τ := E6t) (nd 4) (θ w)) * (tM V - 1) *
        (Xmat (τ := E6t) (nd 2) (-w) * Xmat (τ := E6t) (nd 4) (-θ w)) := by
  refine (tM_conj_sub (xx hθ ⟨1, by decide⟩ w) (xx hθ ⟨1, by decide⟩ (-w)) V
    (tM_xx_mul_neg hθ ⟨1, by decide⟩ w)).trans ?_
  rw [tM_xx1 hθ w, tM_xx1 hθ (-w), map_neg]

theorem tM_conj_fixed2 (V : fixedGroup k θ) (w : ↥(fixedFieldE6 θ)) :
    tM (xx hθ ⟨2, by decide⟩ w * V * xx hθ ⟨2, by decide⟩ (-w)) - 1 =
      Xmat (τ := E6t) (nd 3) (w : k) * (tM V - 1) * Xmat (τ := E6t) (nd 3) (-(w : k)) := by
  refine (tM_conj_sub (xx hθ ⟨2, by decide⟩ w) (xx hθ ⟨2, by decide⟩ (-w)) V
    (tM_xx_mul_neg hθ ⟨2, by decide⟩ w)).trans ?_
  rw [tM_xx2 hθ w, tM_xx2 hθ (-w)]
  rfl

theorem tM_conj_fixed3 (V : fixedGroup k θ) (w : ↥(fixedFieldE6 θ)) :
    tM (xx hθ ⟨3, by decide⟩ w * V * xx hθ ⟨3, by decide⟩ (-w)) - 1 =
      Xmat (τ := E6t) (nd 1) (w : k) * (tM V - 1) * Xmat (τ := E6t) (nd 1) (-(w : k)) := by
  refine (tM_conj_sub (xx hθ ⟨3, by decide⟩ w) (xx hθ ⟨3, by decide⟩ (-w)) V
    (tM_xx_mul_neg hθ ⟨3, by decide⟩ w)).trans ?_
  rw [tM_xx3 hθ w, tM_xx3 hθ (-w)]
  rfl

theorem fin6_cases : ∀ j : Fin (Tag.rank .E6),
    j = nd 0 ∨ j = nd 1 ∨ j = nd 2 ∨ j = nd 3 ∨ j = nd 4 ∨ j = nd 5 := by decide

/-- One `x_j(w)`-conjugation destroys the leading level of `V` (no `Neg` hypothesis needed). -/
theorem tw_raise_step_main (hq : 5 ≤ Nat.card (fixedFieldE6 θ))
    (hFr : ∀ c, θ c = c ^ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2) {m : ℕ} (hm : 2 ≤ m)
    {V : fixedGroup k θ} (hA : LowersHt m (tM V - 1))
    (hne : ¬ LowersHt (m + 1) (tM V - 1)) :
    ∃ (j : Fin (Tag.rank .F4)) (w : Apar θ j),
      ¬ LowersHt m (tM (xx hθ j w * V * xx hθ j (-w)) - 1) := by
  classical
  have hU : UnitStr E6t k := unitStr_simplyLaced (Or.inr (Or.inl rfl)) k
  have hA' : LowersHt (τ := E6t) m (tM V - 1) := hA
  have hne' : ¬ LowersHt (τ := E6t) (m + 1) (tM V - 1) := hne
  have hent : ∃ r c, wtF E6t c = wtF E6t r + m ∧ (tM V - 1) r c ≠ 0 := by
    unfold LowersHt at hne'
    push Not at hne'
    obtain ⟨a, c, hac, hlt⟩ := hne'
    refine ⟨a, c, ?_, hac⟩
    have := hA' a c hac
    push_cast at hlt this
    omega
  obtain ⟨j0, r, c, hsh, hcomm⟩ := raise_exists_j hU (by omega) (tM V - 1) hA' hent
  have hsh' : wtF E6t r + m = wtF E6t c + 1 := hsh
  rcases fin6_cases j0 with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, hw⟩ := pair_entry (θ := θ) _ hq hFr hcard (nd 0) (nd 5) (nd 0) (Or.inl rfl)
      (tM V - 1) r c hcomm
    refine ⟨⟨0, by decide⟩, w, ?_⟩
    refine not_lowers_of_entry _ r c hsh' fun h0 => hw ?_
    have e := congrFun (congrFun (tM_conj_pair0 hθ V w) r) c
    simpa [Matrix.mul_assoc] using e.symm.trans h0
  · obtain ⟨w, hw⟩ := fixed_entry hq (nd 1) (tM V - 1) r c hcomm
    refine ⟨⟨3, by decide⟩, w, ?_⟩
    refine not_lowers_of_entry _ r c hsh' fun h0 => hw ?_
    have e := congrFun (congrFun (tM_conj_fixed3 hθ V w) r) c
    exact e.symm.trans h0
  · obtain ⟨w, hw⟩ := pair_entry (θ := θ) _ hq hFr hcard (nd 2) (nd 4) (nd 2) (Or.inl rfl)
      (tM V - 1) r c hcomm
    refine ⟨⟨1, by decide⟩, w, ?_⟩
    refine not_lowers_of_entry _ r c hsh' fun h0 => hw ?_
    have e := congrFun (congrFun (tM_conj_pair1 hθ V w) r) c
    simpa [Matrix.mul_assoc] using e.symm.trans h0
  · obtain ⟨w, hw⟩ := fixed_entry hq (nd 3) (tM V - 1) r c hcomm
    refine ⟨⟨2, by decide⟩, w, ?_⟩
    refine not_lowers_of_entry _ r c hsh' fun h0 => hw ?_
    have e := congrFun (congrFun (tM_conj_fixed2 hθ V w) r) c
    exact e.symm.trans h0
  · obtain ⟨w, hw⟩ := pair_entry (θ := θ) _ hq hFr hcard (nd 2) (nd 4) (nd 4) (Or.inr rfl)
      (tM V - 1) r c hcomm
    refine ⟨⟨1, by decide⟩, w, ?_⟩
    refine not_lowers_of_entry _ r c hsh' fun h0 => hw ?_
    have e := congrFun (congrFun (tM_conj_pair1 hθ V w) r) c
    simpa [Matrix.mul_assoc] using e.symm.trans h0
  · obtain ⟨w, hw⟩ := pair_entry (θ := θ) _ hq hFr hcard (nd 0) (nd 5) (nd 5) (Or.inr rfl)
      (tM V - 1) r c hcomm
    refine ⟨⟨0, by decide⟩, w, ?_⟩
    refine not_lowers_of_entry _ r c hsh' fun h0 => hw ?_
    have e := congrFun (congrFun (tM_conj_pair0 hθ V w) r) c
    simpa [Matrix.mul_assoc] using e.symm.trans h0

end CFSG.LeanEval.Ore.TwistedE6Core
