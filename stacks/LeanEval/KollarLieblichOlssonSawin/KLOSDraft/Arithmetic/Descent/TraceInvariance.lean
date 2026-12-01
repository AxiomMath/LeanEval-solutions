module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceCurveNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceEval

set_option maxSynthPendingDepth 3

/-!
# D5b: invariance of the Chow trace under extension of algebraically closed fields

Curve route (decision of the lead; `blueprint/B-descent-LNTb-curve.md`).  Spread the section out to
`ψ : V × U ⟶ 𝒥` (`V = Spec R` smooth affine; N1), normalise `ψ₀ = ψ − ψ(w₀)`, apply the pointwise
statement `pointwise_trace` (K) at the `k`-points of `V` and the generic-point statement
`generic_point_lift` (C4).  No compactification, Weil extension or Albanese variety is used.

-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- **LNT (b)**: for `k ⊆ Ω` algebraically closed of characteristic `0`, `U = Spec A` smooth affine
variety over `k` (an affine open of `ℙ^m_k`), `𝒥/U` an abelian scheme with maximal constant pair
`(B, τ)` (in the sense of `Trace.lean`, up to isogeny), every section of `𝒥` over `U_Ω` is
`τ(a) + g`, `a ∈ B(Ω)`, `g ∈ 𝒥(U)`: `𝒥(U_Ω) = τ(B(Ω)) + 𝒥(U_k)`. -/
theorem sections_eq_trace_add [IsAlgClosed k] [CharZero k] [IsDomain A] [Algebra.Smooth k A]
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J)
    (hτ : IsMaxConstantPair' J B τ)
    (s : PtsAt J (baseChangeHom (k := k) (A := A) Ω)) :
    ∃ (a : constPts B Ω) (g : Sections J),
      s = traceAt B J τ a * PtsAt.ofSection J (baseChangeHom (k := k) (A := A) Ω) g := by
  -- spreading out
  obtain ⟨R, _, _, _, _, ω, hωinj, s', hs⟩ := exists_spreading_out J s
  let V : Over (Spec (CommRingCat.of k)) := Over.mk (specStruct k R)
  obtain ⟨ψ, hψ⟩ := exists_evalAt_eq (A := A) R s'
  obtain ⟨ρ⟩ := exists_algHom_of_finiteType k R
  let w0 : constPts V k := constPtsMap ρ (𝟙 V)
  -- the constant section `g = ψ(w₀)` and the normalised map `ψ₀ = ψ - g`
  let u0 : constPts V A := constPtsMap (Algebra.ofId k A) w0
  let g : Sections J := ptsToSections (evalAt (A' := A) ψ u0)
  let x : (baseChangeFun k A).obj V ⟶ J := CartesianMonoidalCategory.toUnit _ ≫ g
  let ψ0 : (baseChangeFun k A).obj V ⟶ J := ψ * x⁻¹
  have hx : evalAt (A' := A) x u0 = evalAt (A' := A) ψ u0 := by
    show evalAt (A' := A) (CartesianMonoidalCategory.toUnit _ ≫ g) u0 = _
    rw [evalAt_toUnit, ofSection_ptsToSections]
  have h0 : evalAt (A' := A) ψ0 u0 = 1 := by
    have := (evalAtHom (A := A) (A' := A) (J := J) u0).map_mul ψ x⁻¹
    have h2 := (evalAtHom (A := A) (A' := A) (J := J) u0).map_inv x
    show evalAt (A' := A) (ψ * x⁻¹) u0 = 1
    have e : evalAt (A' := A) (ψ * x⁻¹) u0 = evalAt (A' := A) ψ u0 * (evalAt (A' := A) x u0)⁻¹ :=
      this.trans (congrArg _ h2)
    rw [e, hx, mul_inv_cancel]
  -- pointwise statement at the `k`-points, generic-point statement at `ω`
  obtain ⟨S, hS, hpt⟩ := pointwise_trace J B τ hτ R ψ0 ρ h0
  obtain ⟨b', hb'⟩ := generic_point_lift J B τ hτ.isConstantPair R Ω ω hωinj ψ0 S hS hpt
  -- `s = ψ(ω)`
  let pΩ : constPts V Ω := constPtsMap ω (𝟙 V)
  let P : constPts V (TensorProduct k A Ω) :=
    constPtsMap (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := Ω)) pΩ
  have hsP : s = evalAt ψ P := by
    let ρ' : TensorProduct k A R →ₐ[k] TensorProduct k A Ω :=
      Algebra.TensorProduct.map (AlgHom.id k A) ω
    let uR : constPts V (TensorProduct k A R) :=
      constPtsMap (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := R)) (𝟙 V)
    have hρ : ρ'.toRingHom.comp (algebraMap A (TensorProduct k A R)) =
        algebraMap A (TensorProduct k A Ω) := tensorMapHom_comp_algebraMap ω
    have h1 : constPtsMap ρ' uR = P := by
      simp only [uR, P, pΩ, constPtsMap_comp]
      congr 1
    calc s = PtsAt.map J (tensorMapHom (A := A) ω) (tensorMapHom_comp_algebraMap _) s' := hs
      _ = PtsAt.map J ρ'.toRingHom hρ (evalAt ψ uR) := by rw [hψ]; rfl
      _ = evalAt ψ (constPtsMap ρ' uR) := evalAt_natural ρ' hρ ψ uR
      _ = evalAt ψ P := by rw [h1]
  -- conclusion
  refine ⟨b', g, ?_⟩
  have hψ' : ψ = ψ0 * x := by simp [ψ0]
  have e2 : evalAt ψ P = evalAt ψ0 P * PtsAt.ofSection J (baseChangeHom (k := k) (A := A) Ω) g := by
    rw [hψ']
    have := (evalAtHom (A := A) (A' := TensorProduct k A Ω) (J := J) P).map_mul ψ0 x
    refine this.trans ?_
    congr 1
    exact evalAt_toUnit g P
  rw [hsP, e2, hb']

end KLOS.Descent

end
