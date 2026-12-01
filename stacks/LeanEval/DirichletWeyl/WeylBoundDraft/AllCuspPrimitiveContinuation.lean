module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspReferenceChange
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPrimitiveCharacter
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPrimitiveContinuation
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnalyticConjugate

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPrimitiveContinuation
open Complex UpperHalfPlane AllCuspLogPackets AllCuspFiniteRowKernel AllCuspBinaryEpstein
open BinaryPrimitiveMatrices MultidimensionalPoisson FiniteRowCharacterProjection
open AllCuspFiniteWeightAction AllCuspReferenceChange
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Genuine continuation of the unprojected original primitive-height row. -/
def row (i j : SingularCusp χ) (z : ℍ) (s : ℂ) : ℂ :=
  ∑ ψ : DirichletCharacter ℂ q,
    BinaryPrimitiveContinuation.continued q (coefficient χ i j ψ) ψ z s

lemma height_eq_sum_project (i j : SingularCusp χ) (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    AllCuspPrimitiveCovariance.rowHeight χ i j z s=
      ∑ ψ : DirichletCharacter ℂ q,BinaryPrimitiveContinuation.heightSeries q (coefficient χ i j ψ) z s := by
  have he (n : BinaryLatticeGCD.Primitive) :
      rowKernel χ i j (n.val 1:ZMod q) (n.val 0:ZMod q)*((representative n • z).im:ℂ)^s=
      ∑ ψ : DirichletCharacter ℂ q,coefficient χ i j ψ (residues 2 q n.val)*((representative n • z).im:ℂ)^s := by
    simp only [coefficient,BinaryThetaInversion.residue_cast,←Finset.sum_mul]
    exact (congrArg (fun v : ℂ=>v*((representative n • z).im:ℂ)^s)
      (sum_project ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) (n.val 1:ZMod q) (n.val 0:ZMod q))).symm
  unfold AllCuspPrimitiveCovariance.rowHeight BinaryPrimitiveContinuation.heightSeries
  simp_rw [he]
  exact Summable.tsum_finsetSum (fun ψ _=>BinaryPrimitiveContinuation.summable_height q _ z hs)

lemma row_eq_height (i j : SingularCusp χ) (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    row χ i j z s=AllCuspPrimitiveCovariance.rowHeight χ i j z s := by
  rw [height_eq_sum_project χ i j z hs]
  apply Finset.sum_congr rfl
  intro ψ _
  exact BinaryPrimitiveContinuation.continued_eq_height q _ ψ (coefficient_scale χ i j ψ) z hs

lemma row_smul (i j : SingularCusp χ) (γ : CongruenceSubgroup.Gamma0 q) (z : ℍ) (s : ℂ) :
    row χ i j (cuspRight χ i γ • z) s=
      (EffectiveNebentypus.character χ (HyperbolicQuotient.gamma0Projection q γ))⁻¹*row χ i j z s := by
  unfold row BinaryPrimitiveContinuation.continued
  change (∑ ψ : DirichletCharacter ℂ q,AllCuspBinaryEpstein.completed χ i j ψ (cuspRight χ i γ • z) s/
    BinaryPrimitiveContinuation.denominator q ψ s)=_
  simp_rw [AllCuspProjectedAction.completed_covariance,mul_div_assoc,Finset.mul_sum]
  rfl

lemma row_change (i j k : SingularCusp χ) (z : ℍ) (s : ℂ) :
    row χ i j (rightBetween χ k i • z) s=row χ k j z s := by
  unfold row BinaryPrimitiveContinuation.continued
  apply Finset.sum_congr rfl
  intro ψ _
  exact congrArg (fun v=>v/BinaryPrimitiveContinuation.denominator q ψ s) (completed_change χ i j k ψ z s)

lemma analyticAt_row (i j : SingularCusp χ) (z : ℍ) {s : ℂ}
    (hs : 1/2≤s.re) (hsHalf : s≠1/2) (hsOne : s≠1) : AnalyticAt ℂ (row χ i j z) s := by
  apply Finset.analyticAt_fun_sum
  intro ψ _
  exact BinaryPrimitiveContinuation.analyticAt_continued q _ ψ z hs hsHalf hsOne

/-- The continued primitive row in the original, rather than inverse, nebentypus convention. -/
def corrected (i j : SingularCusp χ) (z : ℍ) (s : ℂ) : ℂ := conj (row χ i j z (conj s))

lemma corrected_eq_primitive (i j : SingularCusp χ) (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    corrected χ i j z s=AllCuspPrimitiveCharacter.correctedRow χ i j z s := by
  unfold corrected AllCuspPrimitiveCharacter.correctedRow
  rw [row_eq_height χ i j z (by simpa only [conj_re] using hs)]

lemma corrected_smul (i j : SingularCusp χ) (γ : CongruenceSubgroup.Gamma0 q) (z : ℍ) (s : ℂ) :
    corrected χ i j (cuspRight χ i γ • z) s=
      EffectiveNebentypus.character χ (HyperbolicQuotient.gamma0Projection q γ)*corrected χ i j z s := by
  unfold corrected
  rw [row_smul,map_mul,Complex.inv_eq_conj (EffectiveNebentypus.norm_character χ _),conj_conj]

lemma corrected_change (i j k : SingularCusp χ) (z : ℍ) (s : ℂ) :
    corrected χ i j (rightBetween χ k i • z) s=corrected χ k j z s := by
  unfold corrected
  rw [row_change]

lemma analyticAt_corrected (i j : SingularCusp χ) (z : ℍ) {s : ℂ}
    (hs : 1/2≤s.re) (hsHalf : s≠1/2) (hsOne : s≠1) : AnalyticAt ℂ (corrected χ i j z) s := by
  have hc : conj s≠1/2 := by
    intro he
    apply hsHalf
    have ht : conj (2:ℂ)=2 := by
      exact map_ofNat (starRingEnd ℂ) 2
    simpa only [conj_conj,map_div₀,map_one,ht] using congrArg conj he
  have hc1 : conj s≠1 := by
    intro he
    apply hsOne
    simpa only [conj_conj,map_one] using congrArg conj he
  exact AnalyticConjugate.analyticAt_conj_conj (analyticAt_row χ i j z (by simpa only [conj_re] using hs) hc hc1)

/-- A genuine continued global column with the auxiliary input cusp removed. -/
def global (j : SingularCusp χ) (z : ℍ) (s : ℂ) : ℂ :=
  corrected χ j j ((RationalCuspAtlas.matrix j.val)⁻¹ • z) s

lemma global_eq_reference (i j : SingularCusp χ) (z : ℍ) (s : ℂ) :
    global χ j z s=corrected χ i j ((RationalCuspAtlas.matrix i.val)⁻¹ • z) s := by
  unfold global
  have hz : (RationalCuspAtlas.matrix j.val)⁻¹ • z=
      rightBetween χ i j • ((RationalCuspAtlas.matrix i.val)⁻¹ • z) := by
    simp only [rightBetween,←mul_smul,mul_assoc,mul_inv_cancel,mul_one]
  rw [hz,corrected_change]

lemma global_gamma (j : SingularCusp χ) (γ : CongruenceSubgroup.Gamma0 q) (z : ℍ) (s : ℂ) :
    global χ j (γ.val • z) s=KloostermanCosets.nebentypus χ γ*global χ j z s := by
  unfold global
  have hz : (RationalCuspAtlas.matrix j.val)⁻¹ • (γ.val • z)=
      cuspRight χ j γ • ((RationalCuspAtlas.matrix j.val)⁻¹ • z) := by
    simp only [cuspRight,←mul_smul,mul_assoc,mul_inv_cancel,mul_one]
  rw [hz,corrected_smul,EffectiveNebentypus.character_projection]

lemma global_effective (j : SingularCusp χ) (g : HyperbolicQuotient.effectiveGamma0 q) (z : ℍ) (s : ℂ) :
    global χ j (g • z) s=EffectiveNebentypus.character χ g*global χ j z s :=
  EffectiveNebentypus.automorphic χ (F:=fun z=>global χ j z s) (fun γ z=>global_gamma χ j γ z s) g z

lemma analyticAt_global (j : SingularCusp χ) (z : ℍ) {s : ℂ}
    (hs : 1/2≤s.re) (hsHalf : s≠1/2) (hsOne : s≠1) : AnalyticAt ℂ (global χ j z) s :=
  analyticAt_corrected χ j j _ hs hsHalf hsOne

end DirichletWeylBound.AllCuspPrimitiveContinuation
