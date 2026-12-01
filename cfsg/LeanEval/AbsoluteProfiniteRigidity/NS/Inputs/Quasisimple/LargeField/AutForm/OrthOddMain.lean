module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthDefs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthOdd
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthCosets
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthImage
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthAssembly
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthDet
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointDataCoordinateRegular

/-!
# `PΩ_{2n+1}(q)`, `q` odd: aut-form (node `lf-autform`)

`α = conj ω * (diagonal similarity · field)`: a semilinear similarity `(A, σ)` has `A = ν · x · r`,
`ν² =` multiplier, `x ∈ Ω`, `r ∈ {1, -1, h, -h}` diagonal (`h = diag(ν,ν⁻¹)` on one hyperbolic pair).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

open Matrix CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open CFSG.ClassicalGroups.Orthogonal

/-- `PΩ_{2n+1}(q)`, `q` odd, `n ≥ 3`. -/
theorem af_pOmegaOdd_std_form (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Finite K]
    (h2 : (2 : K) ≠ 0) (α : MulAut (matrixProjectiveDerived (coordinateQuadOdd n K))) :
    ∃ γ ∈ pOmegaOddStd n K, ∃ g : matrixProjectiveDerived (coordinateQuadOdd n K),
      α = MulAut.conj g * γ := by
  classical
  revert α
  set Q := coordinateQuadOdd n K with hQdef
  intro α
  haveI : Invertible (2 : K) := invertibleOfNonzero h2
  obtain ⟨hreg, -⟩ := regular_coordinateQuadOdd n K h2 hn
  have hσQ : ∀ (σ : K ≃+* K) (v : Fin (2 * n + 1) → K), Q (fun i => σ (v i)) = σ (Q v) := by
    intro σ v
    rw [hQdef, oddQuad_apply, oddQuad_apply]
    simp [map_sum, map_mul, map_pow]
  have himg := af_odd_image_top n hn K h2
  obtain ⟨g, hg⟩ : ∃ g : similarityPairs Q, matrixProjectiveConjugationHom Q g = α := by
    have : α ∈ matrixProjectiveImage Q := by rw [himg]; trivial
    exact this
  obtain ⟨μ, hμ⟩ := af_linear_part Q hσQ g
  obtain ⟨ν0, hν0⟩ := af_odd_mult_sq Q hreg g.val.left μ hμ
  set A := g.val.left with hAdef
  set σ := g.val.right with hσdef
  set A2 : GL (Fin (2 * n + 1)) K := GeneralLinearGroup.scalar (Fin (2 * n + 1)) ν0⁻¹ * A
    with hA2def
  have hA2 : A2 ∈ matrixIsometries Q := by
    rw [mem_matrixIsometries_iff]
    intro v
    rw [matrixLinearEquiv_apply, hA2def, Units.val_mul]
    have : ((GeneralLinearGroup.scalar (Fin (2 * n + 1)) ν0⁻¹ : GL _ K).val * A.val) *ᵥ v =
        ((ν0⁻¹ : Kˣ) : K) • (A.val *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, af_scalar_mulVec]
    rw [this, QuadraticMap.map_smul, hμ, hν0]
    have hne : ((ν0 : Kˣ) : K) ≠ 0 := ν0.ne_zero
    simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, smul_eq_mul]
    field_simp
  -- three mutually orthogonal hyperbolic pairs
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : (oddPair n K i0).Orth (oddPair n K i1) := oddPair_orth n K (by simp [i0, i1, Fin.ext_iff])
  have h02 : (oddPair n K i0).Orth (oddPair n K i2) := oddPair_orth n K (by simp [i0, i2, Fin.ext_iff])
  have h12 : (oddPair n K i1).Orth (oddPair n K i2) := oddPair_orth n K (by simp [i1, i2, Fin.ext_iff])
  obtain ⟨ν, hν⟩ := FiniteField.exists_nonsquare (af_ringChar_ne_two h2)
  have hodd : Odd (Module.finrank K (Fin (2 * n + 1) → K)) := by simp
  obtain ⟨r, hr, hmemE⟩ := af_orth_cosets_odd (Q := Q) hreg h01 h02 h12 hν hodd
    ⟨matrixLinearIso A2, hA2⟩
  -- `r` is an isometry
  have hrO : r ∈ TauCeti.QuadraticMap.orthogonalGroup Q := by
    have h1 : (matrixLinearIso A2) * r⁻¹ ∈ TauCeti.QuadraticMap.orthogonalGroup Q :=
      elementaryGroup_le_orthogonalGroup Q hmemE
    have h2' : (matrixLinearIso A2)⁻¹ ∈ TauCeti.QuadraticMap.orthogonalGroup Q :=
      inv_mem hA2
    have := mul_mem h2' h1
    have e : (matrixLinearIso A2)⁻¹ * (matrixLinearIso A2 * r⁻¹) = r⁻¹ := by group
    rw [e] at this
    simpa using inv_mem this
  set R : GL (Fin (2 * n + 1)) K := matrixLinearIso.symm r with hRdef
  have hRr : matrixLinearIso R = r := by simp [hRdef]
  have hR : R ∈ matrixIsometries Q := by
    change matrixLinearIso R ∈ TauCeti.QuadraticMap.orthogonalGroup Q
    rw [hRr]; exact hrO
  -- `R` is diagonal
  have hdiag : ∀ j i : Fin (2 * n + 1), i ≠ j → R.val i j = 0 := by
    intro j i hij
    have hentry : R.val i j = r (Pi.single j 1) i := by
      rw [← hRr]
      change R.val i j = (R.val *ᵥ Pi.single j 1) i
      simp [Matrix.mulVec_single_one]
    rw [hentry]
    have hν0 : ν ≠ 0 := fun h => hν (by rw [h]; exact ⟨0, by simp⟩)
    have hH := oddH_diag (K := K) hν0 i0 j i hij
    rcases hr with rfl | rfl | rfl | rfl
    · simp [Pi.single_apply, hij]
    · simp [Pi.single_apply, hij]
    · exact hH
    · rw [LinearEquiv.mul_apply]
      change -(((reflect Q (oVecE n K i0 + (1 : K) • oVecF n K i0) *
        reflect Q (oVecE n K i0 + ν • oVecF n K i0)) (Pi.single j 1)) i) = 0
      rw [hH, neg_zero]
  set x : GL (Fin (2 * n + 1)) K := A2 * R⁻¹ with hxdef
  have hx : x ∈ matrixDerived Q := by
    rw [af_mem_matrixDerived_iff, commutator_coordinateQuadOdd n K h2 hn]
    have : matrixLinearIso x = matrixLinearIso A2 * r⁻¹ := by
      rw [hxdef, map_mul, map_inv, hRr]
    rw [this]
    exact hmemE
  have hs : (SemidirectProduct.inl R * SemidirectProduct.inr σ :
      coordinateSemilinearGroup (2 * n + 1) K) ∈ similarityPairs Q :=
    af_std_mem_sim Q hσQ hR σ
  have hAeq : A = GeneralLinearGroup.scalar (Fin (2 * n + 1)) ν0 * x * R := by
    rw [hxdef, hA2def]
    group
    simp
  have hgv : g.val = SemidirectProduct.inl (GeneralLinearGroup.scalar (Fin (2 * n + 1)) ν0 *
      x * R) * SemidirectProduct.inr σ := by
    rw [← hAeq]
    exact (SemidirectProduct.inl_left_mul_inr_right g.val).symm
  refine ⟨matrixProjectiveConjugationHom Q ⟨_, hs⟩, ⟨⟨_, hs⟩, ?_, rfl⟩,
    matrixProjectiveProjection Q ⟨x, hx⟩, ?_⟩
  · refine ⟨1, rfl, fun a b hab => ?_⟩
    have hleft : ((SemidirectProduct.inl R * SemidirectProduct.inr σ :
        coordinateSemilinearGroup (2 * n + 1) K).left) = R := by simp
    have hab' : R.val (oddIndexEquiv n a) (oddIndexEquiv n b) ≠ 0 := by
      simpa [hleft] using hab
    have hne : oddIndexEquiv n a = oddIndexEquiv n b := by
      by_contra hne
      exact hab' (hdiag _ _ hne)
    have hab2 : a = b := (oddIndexEquiv n).injective hne
    subst hab2
    by_cases ha : oddHyp n a
    · exact Or.inl ⟨ha, rfl⟩
    · exact Or.inr ⟨ha, ha⟩
  · rw [← hg, af_assemble Q g ⟨x, hx⟩ ν0 R σ hgv hs]

end NikolovSegal.Quasisimple.LargeField.AutForm
