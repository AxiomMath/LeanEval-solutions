module

public import LeanEval.Ore.Lie.TwistedE6.G.Coord

/-!
# ²E₆ item I2: the coordinate of `y_j(-w) q y_j(w)`

For `q ∈ Rad j` and `l ≠ j` the `l`-coordinate of `y_j(-w) q y_j(w)` is
`Ecoord l q + κ10 · p + κ01 · p' + κ11 · p p'` with `p = par j w`, `p' = par' j w`, where
`κ10 = κ11 = 0` if `α_{nodeR l}` is not adjacent to `nodeR j`, and `κ01 = κ11 = 0` if it is not
adjacent to `nodeS j`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts
  CFSG.LieType.Universal MinData.Valid

theorem wpsi_neg_orb : ∀ j : Fin (Tag.rank .F4), ∀ i ∈ orbNodes j, ∀ i' ∈ orbNodes j,
    0 ≤ wpsi i (-Pi.single i' 1) ∧ (i = i' → wpsi i (-Pi.single i' 1) = 1) := by
  decide +kernel

theorem wpsi_single_orb : ∀ j l : Fin (Tag.rank .F4), j ≠ l → ∀ i ∈ orbNodes j,
    wpsi i (Pi.single (nodeR l) 1) = 0 ∨ wpsi i (Pi.single (nodeR l) 1) = 1 := by
  decide +kernel

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- adjacency numbers -/
@[expose] def adj1 (j l : Fin (Tag.rank .F4)) : ℤ := wpsi (nodeR j) (Pi.single (nodeR l) 1)
@[expose] def adj2 (j l : Fin (Tag.rank .F4)) : ℤ := wpsi (nodeS j) (Pi.single (nodeR l) 1)

theorem sh_Fo_zero (j : Fin (Tag.rank .F4)) {i : Fin (Tag.rank .E6)} (hi : i ∈ orbNodes j) :
    Sh (Gr i) 0 (Fo k j) := by
  have h := sh_rootOp (k := k) (isRoot_neg_single .E6 (nodeR j)) i
  refine h.mono ?_
  have := (wpsi_neg_orb j i hi (nodeR j) (nodeR_mem j)).1
  have := det_pos
  nlinarith

theorem sh_Fo_d (j : Fin (Tag.rank .F4)) : Sh (Gr (nodeR j)) (Tag.cartan .E6).det (Fo k j) := by
  have h := sh_rootOp (k := k) (isRoot_neg_single .E6 (nodeR j)) (nodeR j)
  have := (wpsi_neg_orb j _ (nodeR_mem j) _ (nodeR_mem j)).2 rfl
  rw [this, mul_one] at h
  exact h

theorem sh_Fo'_zero (j : Fin (Tag.rank .F4)) {i : Fin (Tag.rank .E6)} (hi : i ∈ orbNodes j) :
    Sh (Gr i) 0 (Fo' k j) := by
  match j, hi with
  | ⟨0, h⟩, hi =>
    have h1 := sh_rootOp (k := k) (isRoot_neg_single .E6 (nodeS ⟨0, h⟩)) i
    refine h1.mono ?_
    have := (wpsi_neg_orb ⟨0, h⟩ i hi _ (nodeS_mem _)).1
    have := det_pos
    nlinarith
  | ⟨1, h⟩, hi =>
    have h1 := sh_rootOp (k := k) (isRoot_neg_single .E6 (nodeS ⟨1, h⟩)) i
    refine h1.mono ?_
    have := (wpsi_neg_orb ⟨1, h⟩ i hi _ (nodeS_mem _)).1
    have := det_pos
    nlinarith
  | ⟨2, h⟩, hi => exact Sh.zero _ _
  | ⟨3, h⟩, hi => exact Sh.zero _ _

theorem sh_Fo'_d (j : Fin (Tag.rank .F4)) : Sh (Gr (nodeS j)) (Tag.cartan .E6).det (Fo' k j) := by
  match j with
  | ⟨0, h⟩ =>
    have h1 := sh_rootOp (k := k) (isRoot_neg_single .E6 (nodeS ⟨0, h⟩)) (nodeS ⟨0, h⟩)
    have := (wpsi_neg_orb ⟨0, h⟩ _ (nodeS_mem _) _ (nodeS_mem _)).2 rfl
    rw [this, mul_one] at h1
    exact h1
  | ⟨1, h⟩ =>
    have h1 := sh_rootOp (k := k) (isRoot_neg_single .E6 (nodeS ⟨1, h⟩)) (nodeS ⟨1, h⟩)
    have := (wpsi_neg_orb ⟨1, h⟩ _ (nodeS_mem _) _ (nodeS_mem _)).2 rfl
    rw [this, mul_one] at h1
    exact h1
  | ⟨2, h⟩ => exact Sh.zero _ _
  | ⟨3, h⟩ => exact Sh.zero _ _

theorem conj_gen (j l : Fin (Tag.rank .F4)) (hjl : j ≠ l) {q : fixedGroup k θ}
    (hq : q ∈ Rad (θ := θ) j) (a0 b0 : Fin e6Data.d)
    (hwt : e6Data.wt b0 = e6Data.wt a0 + MinData.toWeight (Pi.single (nodeR l) 1)) :
    ∃ κ01 κ11 : k, (adj1 j l = 0 → entry a0 b0 (mat q * Fo k j) - entry a0 b0 (Fo k j * mat q) = 0
        ∧ κ11 = 0) ∧
      (adj2 j l = 0 → κ01 = 0 ∧ κ11 = 0) ∧
      ∀ w : Apar θ j, entry a0 b0 (mat (yy hθ j (-w) * q * yy hθ j w)) =
        entry a0 b0 (mat q) + (entry a0 b0 (mat q * Fo k j) - entry a0 b0 (Fo k j * mat q)) *
          par j w + κ01 * par' j w + κ11 * (par j w * par' j w) := by
  have hpsi := rad_le_psi j hq
  have hQ1 : Sh (Gr (nodeR j)) 0 (mat q) := sh_of_psiSet j hpsi (nodeR_mem j)
  have hQ2 : Sh (Gr (nodeS j)) 0 (mat q) := sh_of_psiSet j hpsi (nodeS_mem j)
  have hd := det_pos
  have hr := wpsi_single_orb j l hjl (nodeR j) (nodeR_mem j)
  have hs := wpsi_single_orb j l hjl (nodeS j) (nodeS_mem j)
  have g1 : ∀ i, Gr i b0 = Gr i a0 + (Tag.cartan .E6).det * wpsi i (Pi.single (nodeR l) 1) :=
    fun i => e6Data.isGrading_fgrade (wpsi i) _ _ _ hwt
  obtain ⟨k01, k11, h1, h2, h3⟩ := conj_entry (G := Gr (nodeR j)) (G' := Gr (nodeS j))
    (d := (Tag.cartan .E6).det) (sh_Fo_d j) (sh_Fo_zero j (nodeS_mem j))
    (sh_Fo'_zero j (nodeR_mem j)) (sh_Fo'_d j) hQ1 hQ2 a0 b0
    (by change Gr (nodeR j) b0 < _; rw [g1 (nodeR j)]; rcases hr with h | h <;> rw [h] <;> omega)
    (by change Gr (nodeS j) b0 < _; rw [g1 (nodeS j)]; rcases hs with h | h <;> rw [h] <;> omega)
  refine ⟨k01, k11, fun h0 => h1 ?_, fun h0 => h2 ?_, fun w => ?_⟩
  · rw [g1 (nodeR j)]; have : wpsi (nodeR j) (Pi.single (nodeR l) 1) = 0 := h0
    rw [this]; omega
  · rw [g1 (nodeS j)]; have : wpsi (nodeS j) (Pi.single (nodeR l) 1) = 0 := h0
    rw [this]; omega
  · rw [mat_mul, mat_mul, mat_yy hθ, mat_yy hθ, par_neg, par'_neg]
    exact h3 _ _

theorem conj_coord (j l : Fin (Tag.rank .F4)) (hjl : j ≠ l) {q : fixedGroup k θ}
    (hq : q ∈ Rad (θ := θ) j) :
    ∃ κ10 κ01 κ11 : k, (adj1 j l = 0 → κ10 = 0 ∧ κ11 = 0) ∧
      (adj2 j l = 0 → κ01 = 0 ∧ κ11 = 0) ∧
      ∀ w : Apar θ j, Ecoord l (yy hθ j (-w) * q * yy hθ j w) =
        Ecoord l q + κ10 * par j w + κ01 * par' j w + κ11 * (par j w * par' j w) := by
  obtain ⟨k01, k11, h1, h2, h3⟩ := conj_gen hθ j l hjl hq (vA l) (vB l) (vB_wt l)
  exact ⟨_, k01, k11, h1, h2, h3⟩

end CFSG.LeanEval.Ore.TwistedE6Core
