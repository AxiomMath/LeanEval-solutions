module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GlobalZAllPrimes
public import LeanEval.DirichletWeyl.WeylBoundDraft.DualLocalMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalDualTerm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.DualAllPrimes

open Complex MeasureTheory GlobalZAllPrimes LocalZProduct DualLProduct

/-- The nonprincipal expression formed from the literal q-supported natural series. -/
def nonprincipal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) : ℂ :=
  DualMomentTransfer.average (fun ψ => naturalSeries ψ.val χ) s

/-- The actual principal term of the finite character expansion. -/
def principal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) : ℂ :=
  (q.totient : ℂ)⁻¹ * naturalSeries 1 χ s * DualLRatio.ratio (1 : DirichletCharacter ℂ q) s

/-- The complete continued finite character expression; its original H-series identity is separate. -/
def expression {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) : ℂ :=
  (q.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
    naturalSeries ψ χ s * DualLRatio.ratio ψ s

/-- Exact principal/nonprincipal decomposition, including q=1. -/
theorem expression_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) :
    expression χ s = principal χ s + nonprincipal χ s := by
  classical
  let f : DirichletCharacter ℂ q → ℂ := fun ψ => naturalSeries ψ χ s * DualLRatio.ratio ψ s
  have he : (∑ ψ ∈ Finset.univ.erase 1, f ψ) = ∑ ψ : Nonprincipal q, f ψ.val := by
    apply Finset.sum_subtype
    intro ψ
    simp
  have hsum := Finset.add_sum_erase Finset.univ f (by simp : (1 : DirichletCharacter ℂ q) ∈ Finset.univ)
  change (q.totient : ℂ)⁻¹ * ∑ ψ, f ψ =
    (q.totient : ℂ)⁻¹ * naturalSeries 1 χ s * DualLRatio.ratio (1 : DirichletCharacter ℂ q) s +
      (q.totient : ℂ)⁻¹ * ∑ ψ : Nonprincipal q, f ψ.val
  rw [← hsum, he, mul_add]
  simp only [f, mul_assoc]

/-- The true series coefficients obey the uniform q-bound under exactly the prime-field input. -/
theorem exists_naturalSeries_bound {A : ℝ} (hA : 2 ≤ A)
    (hprime : PrimeFieldCharacterSumBound A) (a ε : ℝ) (ha : 1/2 < a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ ψ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ s : Fin 4 → ℂ,
      (∀ i, a ≤ (s i).re) → ‖naturalSeries ψ χ s‖ ≤ C * (q : ℝ)^(3/2+ε) := by
  obtain ⟨C,hC,hprod⟩ := exists_product_bound hA hprime a ε ha hε
  refine ⟨C,hC,?_⟩
  intro q _ hq ψ χ hχ s hs
  rw [norm_naturalSeries hq ψ χ hχ s (fun i => ha.trans_le (hs i))]
  exact hprod q hq (localFamily ψ) (localFamily χ) (localFamily_primitive χ hχ)
    (localTwist ψ) (localTwist_zero ψ) (fun r i n => (norm_localTwist ψ r i n).le) s hs

/-- Actual coefficient restrictions to shifted vertical lines are continuous. -/
theorem continuous_naturalSeries_slice {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (ψ χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (σ v : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i) :
    Continuous (fun t : ℝ => naturalSeries ψ χ (verticalSlice σ v t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hd := differentiableAt_naturalSeries hq ψ χ hχ (verticalSlice σ v t)
    (by intro i; fin_cases i <;> simpa [verticalSlice] using hσ _)
  exact hd.continuousAt.comp (by unfold verticalSlice; fun_prop)

/-- Joint holomorphy of the nonprincipal term on the full product half-plane. -/
theorem differentiableAt_nonprincipal {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (s : Fin 4 → ℂ)
    (hs : ∀ i, 1/2 < (s i).re) : DifferentiableAt ℂ (nonprincipal χ) s := by
  have hd : 1 < (s 0+s 3).re := by simp only [Complex.add_re]; linarith [hs 0, hs 3]
  have hi (ψ : Nonprincipal q) : DifferentiableAt ℂ
      (fun z => naturalSeries ψ.val χ z * DualLRatio.ratio ψ.val z) s :=
    (differentiableAt_naturalSeries hq ψ.val χ hχ s hs).mul
      (DualLRatio.differentiableAt_ratio ψ hd)
  unfold nonprincipal DualMomentTransfer.average
  exact (DifferentiableAt.fun_sum (fun ψ _ => hi ψ)).const_mul _

/-- All-prime literal-series version of the shifted dual moment estimate. -/
theorem exists_nonprincipal_moment_bound {A : ℝ} (hA : 2 ≤ A)
    (hprime : PrimeFieldCharacterSumBound A) (a ε : ℝ) (ha : 1/2 < a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T : ℝ, 1 ≤ T →
      ∀ σ v : Fin 4 → ℝ, (∀ i, a ≤ σ i) →
      (∫ t in -T..T, ‖nonprincipal χ (verticalSlice σ v t)‖) ≤
        C * (q : ℝ)^(3/2+ε) * (T+∑ i : Fin 4, |v i|)^(1+ε) := by
  obtain ⟨D,hD,hcoeff⟩ := exists_naturalSeries_bound hA hprime a (ε/3) ha (by positivity)
  obtain ⟨C,hC,htrans⟩ := DualMomentTransfer.exists_arithmetic_transfer a ε ha hε
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro q _ hq χ hχ T hT σ v hσ
  apply htrans q T hT σ v hσ (fun ψ => naturalSeries ψ.val χ)
    (fun ψ => continuous_naturalSeries_slice hq ψ.val χ hχ σ v (fun i => ha.trans_le (hσ i))) D hD.le
  intro ψ t _
  exact hcoeff q hq ψ.val χ hχ (verticalSlice σ v t)
    (by intro i; fin_cases i <;> simpa [verticalSlice] using hσ _)

/-- Exact identification of the principal term with the proved local expression. -/
theorem principal_eq {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (s : Fin 4 → ℂ)
    (hs : ∀ i, 1/2 < (s i).re) :
    principal χ s = PrincipalDualTerm.term (localFamily χ) (localTwist (1 : DirichletCharacter ℂ q)) s := by
  unfold principal PrincipalDualTerm.term
  rw [naturalSeries_eq hq 1 χ hχ s hs, globalPhase_one, one_mul]
  have hf : localFamily (1 : DirichletCharacter ℂ q) = fun _ => 1 := funext localFamily_one
  rw [hf]

/-- The principal term is holomorphic away from its four potential polar hyperplanes. -/
theorem differentiableAt_principal {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (s : Fin 4 → ℂ)
    (hs : ∀ i, 1/2 < (s i).re) (hpole : ∀ i, s i ≠ 1) :
    DifferentiableAt ℂ (principal χ) s := by
  exact ((differentiableAt_naturalSeries hq 1 χ hχ s hs).const_mul _).mul
    (PrincipalDualTerm.differentiableAt_ratio (q := q) s hpole
      (by simp only [Complex.add_re]; linarith [hs 0, hs 3]))

/-- Unconditional q^epsilon principal bound for all cube-free conductors. -/
theorem exists_principal_bound (a ε : ℝ) (ha : 1 < a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ s : Fin 4 → ℂ,
      (∀ i, a ≤ (s i).re) → ‖principal χ s‖ ≤ C * (q : ℝ)^ε := by
  obtain ⟨C,hC,hbound⟩ := PrincipalDualTerm.exists_term_bound a ε ha hε
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ s hs
  rw [principal_eq hq χ hχ s (fun i => (by linarith : 1/2 < a).trans_le (hs i))]
  exact hbound q hq (localFamily χ) (localFamily_primitive χ hχ) (localTwist (1 : DirichletCharacter ℂ q))
    (localTwist_zero (1 : DirichletCharacter ℂ q)) (fun r i n => (norm_localTwist (1 : DirichletCharacter ℂ q) r i n).le) s hs

end DirichletWeylBound.DualAllPrimes
