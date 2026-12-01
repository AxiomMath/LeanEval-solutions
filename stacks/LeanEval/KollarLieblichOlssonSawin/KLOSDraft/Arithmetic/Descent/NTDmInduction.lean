module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTD
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertN
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDmInductionAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Chart

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# NTD over `ℙᵐ`: reduction to a one-variable Hilbert-set NTD and an induction step

`NTDmStmt k K m` is the statement of `neron_torsion_descent_Pm` for fixed `k`, `K`, `m`
(with nested Hilbert sets `IsNestedHilbert`, defined here).  We reduce it to two sorried lemmas:

* `neron_torsion_descent_hilbert_one` (`m = 1`): the Hilbert-set form of the one-variable NTD.
  Math: Néron's specialization theorem.  In `NTD.lean` (`good_points`) the set of good `a ∈ k` is only
  shown to be infinite; the Mordell–Weil group `J(k[X]_f)` is finitely generated (Lang–Néron), and
  for a finitely generated subgroup the set of `a` where specialization is injective on the
  non-torsion part contains a Hilbert set (Serre, *Lectures on the Mordell–Weil theorem* §9.6;
  Hilbert irreducibility for the finitely many `n`-division fields).
* `neron_torsion_descent_step` (`m = n → m = n+1`): moved to `NTDmStep.lean` (proved from 4 sorried lemmas there).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
  KLOS.Neron KLOS.Neron.Spec KLOS.Ji

universe u

namespace KLOS.Descent

/-- Nested (iterated fibred) Hilbert sets `H ⊆ kᵐ`. -/
def IsNestedHilbert (k : Type*) [Field k] : (m : ℕ) → Set (Fin m → k) → Prop
  | 0, H => H.Nonempty
  | m + 1, H => ∃ H' : Set (Fin m → k), IsNestedHilbert k m H' ∧
      ∀ a ∈ H', IsHilbertSet {t : k | (Fin.cons t a : Fin (m + 1) → k) ∈ H}

variable {k : Type u} [Field k]

/-- The `k`-rational point of `ℙᵐ_k` with affine coordinates `a` (in the chart `X₀ ≠ 0`). -/
def ptOfCoords {m : ℕ} (a : Fin m → k) : Spec (CommRingCat.of k) ⟶ Pn k m :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval a)) ≫ KLOS.Ji.chart k m

variable (k) in
/-- The statement of `neron_torsion_descent_Pm` for fixed `k`, `K`, `m`. -/
def NTDmStmt (K : Type u) [Field K] [Algebra k K] (m : ℕ) : Prop :=
  ∀ {U T : Scheme.{u}} {j : U ⟶ Pn k m} {π : T ⟶ U}, SettingPn k m U T j π →
    (∀ x : U.picardGroup, IsOfFinAddOrder x) →
    ∃ H : Set (Fin m → k), IsNestedHilbert k m H ∧
      ∀ a ∈ H, ∀ u : RatPt (j ≫ Pn.toSpec k m), u.1 ≫ j = ptOfCoords a →
        SpecKerTorsionK (j ≫ Pn.toSpec k m) π u K

/-- **Rational points of `U` over a chart point (sorried; size: small).**  If the chart `c` of `U`
is standard (`ChartCompat`) and `j` is an open immersion (hence a monomorphism), then every rational
point `u` of `U` lying over the chart point `t` of `ℙ¹` (`f(t) ≠ 0`) is `c.pt t`.
Math: `c.pt t ≫ j = Spec.map (eval t) ≫ chart k 1 = ptOfCoords (fun _ => t)`
(`eval t ∘ chartRho f = MvPolynomial.eval (fun _ => t)`, checked on `C` and `X`); cancel `j`. -/
theorem ratPt_eq_chart_pt {U : Scheme.{u}} {j : U ⟶ P1 k} [IsOpenImmersion j] {f : k[X]}
    (c : Spec.Chart (j ≫ P1.toSpec k) f) (hc : ChartCompat c) (t : k) (ht : f.eval t ≠ 0)
    (u : RatPt (j ≫ Pn.toSpec k 1)) (hu : u.1 ≫ j = ptOfCoords (fun _ : Fin 1 => t)) :
    u = c.pt t ht := by
  have hring : (evalAway f t ht).toRingHom.comp (chartRho f) =
      (MvPolynomial.eval (fun _ : Fin 1 => t) : MvPolynomial (Fin 1) k →+* k) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [chartRho]
    · simp [chartRho, evalAway]
  have h2 : CommRingCat.ofHom (chartRho f) ≫ CommRingCat.ofHom (evalAway f t ht).toRingHom =
      CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 1 => t)) := by
    rw [← CommRingCat.ofHom_comp, ← hring]
  apply Subtype.ext
  show u.1 = Spec.map (CommRingCat.ofHom (evalAway f t ht).toRingHom) ≫ c.ι
  rw [← cancel_mono j, hu, Category.assoc, hc, ← Category.assoc, ← Spec.map_comp, h2]
  rfl

/-- **Hilbert-set NTD over `ℙ¹`.**  There is a one-variable Hilbert set
`H ⊆ k` such that every rational point of `U` over the chart point `t ∈ H` is good over `K`.
Route: Néron specialization for the finitely generated group `J(k[X]_f)` (Lang–Néron), via
`good_points_hilbert` (`NTDmInductionAux.lean`, the Hilbert-set form of `good_points`) for the
relative Jacobian over a *standard* chart (`exists_relJacobian_model_standard`), then
`specKerTorsionK_of_datum` as in `neron_torsion_descent`. -/
theorem neron_torsion_descent_hilbert_one [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (K : Type u) [Field K] [Algebra k K] {U T : Scheme.{u}} {j : U ⟶ Pn k 1} {π : T ⟶ U}
    (h : SettingPn k 1 U T j π) (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x) :
    ∃ H : Set k, IsHilbertSet H ∧ ∀ t ∈ H, ∀ u : RatPt (j ≫ Pn.toSpec k 1),
      u.1 ≫ j = ptOfCoords (fun _ : Fin 1 => t) →
        SpecKerTorsionK (j ≫ Pn.toSpec k 1) π u K := by
  haveI : Infinite k := Infinite.of_injective ((↑) : ℕ → k) Nat.cast_injective
  haveI := h.isOpenImmersion
  have h' : Setting k U T j π :=
    ⟨h.isOpenImmersion, h.nonempty, h.notSurjective, h.smooth, h.projective, h.connected⟩
  obtain ⟨f, hf, c, R, hcomp, ⟨M⟩⟩ := exists_relJacobian_model_standard h'
  obtain ⟨N, hN, hgood⟩ := good_points_hilbert (J := R.J) hk hf
  refine ⟨N, hN, fun t ht u hu => ?_⟩
  obtain ⟨ha, hJ⟩ := hgood t ht
  rw [ratPt_eq_chart_pt c hcomp t ha u hu]
  refine specKerTorsionK_of_algClosure h' _ K ?_
  obtain ⟨D⟩ := relJacobian_baseChange h' c R M (AlgebraicClosure K)
  exact specKerTorsionK_of_datum h' c R _ D t ha (hJ _)

end KLOS.Descent

end
