module

public import LeanEval.Ore.Lie.TrialityD4.GaussTwCoord
public import LeanEval.Ore.Lie.F4.GaussH2Deg

/-!
# ³D₄: the dirt property (item I2(b),(c))

For the pair `(j, k) = (0, 1)` (long root `α₂` moved, short orbit coordinate read off) the dirt
polynomial is `y_conj_coord_poly` of the untwisted `D₄` calculus at `(k, i) = (α₂, α₁)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg.TwistedD4
  CFSG.LeanEval.Ore.GaussAbstract CFSG.TauCetiBridge.BigCell CFSG.LieType.Steinberg.Adjoint

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

theorem yy_zero_end (b : Apar σ ⟨0, by decide⟩) :
    (((yy hσ ⟨0, by decide⟩ b : twistedGroup σ) : adjointGroup d4 K) : ModGL d4 K) =
      yUnit d4 K (nd 2) (Apar.toK σ ⟨0, by decide⟩ b) := by
  change ((slLong σ hσ (vSL (b : fixedField σ)) : twistedGroup σ) : adjointGroup d4 K).1 = _
  have h := congrArg (fun g : adjointGroup d4 K => (g : ModGL d4 K)) (slLongE_lower σ b)
  refine h.trans ?_
  rw [xPar_neg_simple, RootOperatorFamily.coe_eltElement, RootOperatorFamily.eltUnit_neg_simple]
  rfl

section Abstract

variable {G : Type*} [Group G] {n : ℕ} {A : Fin n → Type} [∀ j, Field (A j)]

/-- `DirtProp` reduces to a statement about the `k`-coordinate of `y_j(-w) q y_j(w)`, `q ∈ Rad j`. -/
theorem dirt_of_core (C : GaussCore G n A)
    (hcore : ∀ (j k : Fin n), k ≠ j → ∀ {U : G} {b : A j} {bk : A k},
      C.Coord j U b → C.Coord k U bk → bk ≠ 0 →
      ∃ B : Finset (A j), B.card ≤ C.bad j k ∧ ∀ w ∉ B, ∀ c : A k,
        C.Coord k (C.y j (-w) * (U * C.x j (-b)) * C.y j w) c → c ≠ 0) :
    DirtProp C := by
  intro j k hkj U b bk hb hbk hne
  obtain ⟨B, hBc, hB⟩ := hcore j k hkj hb hbk hne
  refine ⟨B, hBc, fun w h hh b' hw => ?_⟩
  obtain ⟨q0, hq0, hU⟩ := hb
  have hUq : U * C.x j (-b) = q0 := by
    rw [hU, mul_assoc, ← C.x_add, add_neg_cancel, C.x_zero, mul_one]
  have hV : C.y j (-w) * (U * C.x j (-b)) * C.y j w ∈ C.Rad j := by
    rw [hUq, GaussCore.y_neg]
    have := C.conj_rad j (C.y_mem_levi j (-w)) hq0
    rwa [GaussCore.y_neg, inv_inv] at this
  obtain ⟨c, hc⟩ := GaussCore.Coord.exists (C := C) (k := k) (C.rad_le_pos j hV)
  have hc0 := hB w hw c hc
  obtain ⟨ε, hε⟩ := GaussCore.Coord.torus (C := C) (k := k) (T := h⁻¹) (inv_mem hh)
  have h1 := hε _ _ hc
  rw [inv_inv] at h1
  refine ⟨(ε : A k) * c, mul_ne_zero ε.ne_zero hc0, ?_⟩
  exact GaussCore.Coord.mul_x (C := C) hkj.symm h1 b'

end Abstract

open CFSG.LeanEval.Ore.Chev in
theorem ddeg_d4_le_one : ddeg d4 (nd 2) (nd 0) ≤ 1 := by
  have hne : (nd 0 : Fin d4.rank) ≠ nd 2 := by decide
  have h1 : (-(Pi.single (nd 0) 1 : Fin d4.rank → ℤ)) ≠ Pi.single (nd 2) 1 := fun h => by
    have := congrFun h (nd 0)
    simp [Pi.single_apply, hne] at this
  have h2 : (-(Pi.single (nd 0) 1 : Fin d4.rank → ℤ)) ≠ -Pi.single (nd 2) 1 := fun h => by
    have := congrFun (neg_injective h) (nd 0)
    simp [Pi.single_apply, hne] at this
  have := LieType.Chevalley.EvenOddRadical.string_le_one (τ := d4) (Or.inl rfl)
    (isRoot_neg_single d4 (nd 0)) h1 h2
  unfold ddeg
  omega

open CFSG.LeanEval.Ore.Chev in
theorem ecoord_y_conj (w : fixedField σ) (q : twistedGroup σ) :
    Ecoordt ⟨1, by decide⟩ (yy hσ ⟨0, by decide⟩ (-w) * q * yy hσ ⟨0, by decide⟩ w) =
      (Ymat (nd 2) (-(w : K)) *
        natMat d4 K (((q : adjointGroup d4 K) : ModGL d4 K) : Module.End K (RootModule d4 K)) *
        Ymat (nd 2) (w : K)) (idxH (nd 0)) (idxNeg (nd 0)) := by
  have e1 : ((((yy hσ ⟨0, by decide⟩ (-w) : twistedGroup σ) : adjointGroup d4 K) : ModGL d4 K) :
      Module.End K (RootModule d4 K)) = (yUnit d4 K (nd 2) (-(w : K)) : Module.End K (RootModule d4 K)) := by
    rw [yy_zero_end hσ (-w)]
    rfl
  have e2 : ((((yy hσ ⟨0, by decide⟩ w : twistedGroup σ) : adjointGroup d4 K) : ModGL d4 K) :
      Module.End K (RootModule d4 K)) = (yUnit d4 K (nd 2) (w : K) : Module.End K (RootModule d4 K)) := by
    rw [yy_zero_end hσ w]
    rfl
  unfold Ecoordt
  simp only [Subgroup.coe_mul, Units.val_mul, e1, e2, map_mul]
  rfl

open CFSG.LeanEval.Ore.Chev Polynomial in
theorem core01 [Finite K] (q : twistedGroup σ) {bk : K} (hbk : bk ≠ 0)
    (hEq : Ecoordt ⟨1, by decide⟩ q = bk) :
    ∃ B : Finset (fixedField σ), B.card ≤ 1 ∧ ∀ w ∉ B,
      Ecoordt ⟨1, by decide⟩ (yy hσ ⟨0, by decide⟩ (-w) * q * yy hσ ⟨0, by decide⟩ w) ≠ 0 := by
  classical
  have hne : (nd 0 : Fin d4.rank) ≠ nd 2 := by decide
  obtain ⟨R, hRdeg, hReval, hR0, -⟩ := y_conj_coord_poly (τ := d4) (K := K) hne
    (natMat d4 K (((q : adjointGroup d4 K) : ModGL d4 K) : Module.End K (RootModule d4 K)))
  have hR0' : R.coeff 0 = bk := by rw [hR0, ← hEq]; rfl
  have hRne : R ≠ 0 := fun h => hbk (by rw [← hR0', h]; simp)
  haveI : Fintype (fixedField σ) := Fintype.ofFinite _
  refine ⟨Finset.univ.filter fun w : fixedField σ => R.eval (w : K) = 0, ?_, fun w hw => ?_⟩
  · calc _ ≤ R.roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun w : fixedField σ => (w : K)) (fun w hw => ?_) ?_
          · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw
            simp [Multiset.mem_toFinset, mem_roots hRne, hw]
          · intro a _ b _ h; exact Subtype.ext h
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := card_roots' R
      _ ≤ 1 := hRdeg.trans ddeg_d4_le_one
  · rw [ecoord_y_conj hσ w q, hReval]
    simpa using hw

end CFSG.LeanEval.Ore.TrialityD4Core
