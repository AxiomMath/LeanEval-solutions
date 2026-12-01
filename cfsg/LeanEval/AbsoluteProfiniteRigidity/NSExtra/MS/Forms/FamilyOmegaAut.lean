module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.FamilyOmegaBasic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthOddMain
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthPlusMain
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthMinusMain
public import CFSG.ClassicalInvolution.ModelFacts.OrthAutSim
public import CFSG.LocalAnalysis.SteinbergBTEvenOrthogonalFixedNoSL2
public import CFSG.LocalAnalysis.ComponentClassification.CatFactsL4U4Omega

/-!
# Forms families: automorphisms of `PΩ(Q)` are semilinear (odd, plus, minus models)

`BLUEPRINT-MSForms.md` §4.  From automorphism normal forms (`NS/Inputs/Quasisimple/LargeField/AutForm/`:
`af_pOmegaOdd_std_form` (`n ≥ 3`), `af_pOmegaPlus_std_form` (`n ≥ 5`, no triality),
`af_pOmegaMinus_std_form`) — every automorphism is conjugation by a semilinear similarity pair
(`stdOrth`, `similarityPairs Q`).  Transport to `StatedProj (StatedOmega Q)` and to `semiConj`,
giving the `AutSemilinear` field of `FormFamilyData` (cf. Kleidman–Liebeck, ch. 2 on `Aut PΩ`).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

section Generic

open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
  CFSG.ComponentClassification.CatalogueBOrthogonalPointData
  CFSG.ComponentClassification.CatalogueBOrthogonalPointReindexCovariance

/-- If an automorphism of the coordinate model `PΩ(reindex eI Q)` is a conjugation by a
semilinear similarity pair, then it is induced by a semilinear conjugation normalising `Ω(Q₀)`. -/
theorem semilinear_of_mem_image {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    [Finite K] {d : ℕ} (eI : ι ≃ Fin d) (Q : QuadraticForm K (ι → K)) {Q₀ : (ι → K) → K}
    (hQ : ⇑Q = Q₀) (β : MulAut (StatedProj (StatedOmega Q₀)))
    (hmem : MulAut.congr (statedProjectiveReindexEquiv eI Q hQ) β ∈
      matrixProjectiveImage (reindexQuadraticForm eI Q)) :
    ∃ (A : GL ι K) (φ : K ≃+* K), SemiNormalizes (StatedOmega Q₀) A φ ∧
      ∀ x y : StatedOmega Q₀, (y : GL ι K) = semiConj A φ x →
        β (projS (StatedOmega Q₀) x) = projS (StatedOmega Q₀) y := by
  obtain ⟨A, φ, μ, -, hy⟩ := CFSG.ClassicalInvolution.ModelFacts.OrthAut.exists_similarity_of_mem_image
    eI Q hQ β hmem
  have hle : (StatedOmega Q₀).map (semiConj A φ).toMonoidHom ≤ StatedOmega Q₀ := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy1, -⟩ := hy ⟨x, hx⟩
    have : semiConj A φ x = A * CFSG.ComponentClassification.CatalogueBHigherLinearField.glFieldEquiv ι φ x * A⁻¹ := rfl
    rw [MulEquiv.coe_toMonoidHom, this]
    exact hy1 ▸ y.2
  refine ⟨A, φ, ?_, fun x y hxy => ?_⟩
  · refine Subgroup.eq_of_le_of_card_ge hle ?_
    rw [Subgroup.card_map_of_injective (semiConj A φ).injective]
  · obtain ⟨y', hy1, hy2⟩ := hy x
    have : y = y' := Subtype.ext (hxy.trans hy1.symm)
    subst this
    exact hy2

/-- If every automorphism of the coordinate model `PΩ(reindex eI Q)` is a conjugation by a
semilinear similarity pair, then `Ω(Q₀)` has only semilinear automorphisms. -/
theorem autSemilinear_of_mem_image {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    [Finite K] {d : ℕ} (eI : ι ≃ Fin d) (Q : QuadraticForm K (ι → K)) {Q₀ : (ι → K) → K}
    (hQ : ⇑Q = Q₀)
    (hmem : ∀ α : MulAut (matrixProjectiveDerived (reindexQuadraticForm eI Q)),
      α ∈ matrixProjectiveImage (reindexQuadraticForm eI Q)) :
    AutSemilinear (StatedOmega Q₀) := fun β =>
  semilinear_of_mem_image eI Q hQ β (hmem _)

end Generic

variable (n : ℕ) (K : Type) [Field K] [Fintype K]

open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
  CFSG.ComponentClassification.CatalogueBOrthogonalPointData
  NikolovSegal.Quasisimple.LargeField.AutForm in
/-- An automorphism of `PΩ(Q)` of the form `conj g * γ` with `γ` a standard orthogonal automorphism (`stdOrth`) lies in the image of the semilinear conjugations (`matrixProjectiveImage`). -/
theorem mem_image_of_stdOrth {d : ℕ} {ι : Type} (Q : QuadraticForm K (Fin d → K)) (e : ι ≃ Fin d)
    (hyp : ι → Prop) (P : Set (Equiv.Perm ι)) (α : MulAut (matrixProjectiveDerived Q))
    (h : ∃ γ ∈ stdOrth Q e hyp P, ∃ g : matrixProjectiveDerived Q, α = MulAut.conj g * γ) :
    α ∈ matrixProjectiveImage Q := by
  obtain ⟨γ, ⟨s, -, rfl⟩, g, rfl⟩ := h
  exact mul_mem (CFSG.LocalAnalysis.SteinbergBT.inner_le_matrixProjectiveImage Q ⟨g, rfl⟩) ⟨s, rfl⟩

open NikolovSegal.Quasisimple.LargeField.AutForm
  CFSG.ComponentClassification.CatalogueBOrthogonalPointData in
/-- Automorphisms of `PΩ_{2n+1}(K)` are semilinear (`af_pOmegaOdd_std_form`). -/
theorem statedOmegaOdd_autSemilinear (hn : 3 ≤ n) (h2 : (2 : K) ≠ 0) :
    AutSemilinear (StatedOmega (StatedQuadOdd n K)) := by
  haveI : Finite K := inferInstance
  refine autSemilinear_of_mem_image (oddIndexEquiv n)
    (CFSG.LieType.Universal.Spin.quadOdd n K) (CFSG.LieType.Universal.Spin.coe_quadOdd n K)
    fun α => mem_image_of_stdOrth K _ (oddIndexEquiv n) (oddHyp n) {1} α ?_
  exact NikolovSegal.Quasisimple.LargeField.AutForm.af_pOmegaOdd_std_form n hn K h2 α

open NikolovSegal.Quasisimple.LargeField.AutForm
  CFSG.ComponentClassification.CatalogueBOrthogonalPointData in
/-- Automorphisms of `PΩ⁺_{2n}(K)`, `n ≥ 5`, are semilinear (`af_pOmegaPlus_std_form`). -/
theorem statedOmegaPlus_autSemilinear (hn : 5 ≤ n) :
    AutSemilinear (StatedOmega (StatedQuadPlus n K)) := by
  haveI : Finite K := inferInstance
  refine autSemilinear_of_mem_image (plusIndexEquiv n)
    (CFSG.LieType.Universal.Spin.quadPlus n K) (CFSG.LieType.Universal.Spin.coe_quadPlus n K)
    fun α => mem_image_of_stdOrth K _ (plusIndexEquiv n) (fun _ => True)
      {1, Equiv.swap (Sum.inl ⟨n - 1, by omega⟩) (Sum.inr ⟨n - 1, by omega⟩)} α ?_
  exact NikolovSegal.Quasisimple.LargeField.AutForm.af_pOmegaPlus_std_form n hn K α

open NikolovSegal.Quasisimple.LargeField.AutForm
  CFSG.ComponentClassification.CatalogueBOrthogonalPointData in
/-- Automorphisms of `PΩ⁻_{2n}(K)`, `n ≥ 4`, are semilinear (`af_pOmegaMinus_std_form`). -/
theorem statedOmegaMinus_autSemilinear (hn : 4 ≤ n) (b c : K)
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    AutSemilinear (StatedOmega (StatedQuadMinus n K b c)) := by
  haveI : Finite K := inferInstance
  refine autSemilinear_of_mem_image (minusIndexEquiv n (by omega))
    (CFSG.LieType.Universal.Spin.quadMinus n K b c)
    (CFSG.ComponentClassification.CatFactsL4U4.coe_quadMinus n b c)
    fun α => mem_image_of_stdOrth K _ (minusIndexEquiv n (by omega)) (minusHyp n) {1} α ?_
  exact NikolovSegal.Quasisimple.LargeField.AutForm.af_pOmegaMinus_std_form n (by omega) hn K
    b c hirr α

end NikolovSegal.MS.Forms
