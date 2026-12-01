module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceK
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceLam
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveHomSteps

set_option maxSynthPendingDepth 3

/-!
# K (`pointwise_trace`) assembled: `curve_hom'` (klos-av-E, `CurveHomSteps.lean`) + `lam_factor` +
`eq_of_map_eq` + divisibility.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec KLOS.AV

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- **K, dense form, proved from the sub-lemmas.** -/
theorem pointwise_trace_split [IsAlgClosed k] [CharZero k] [IsDomain A] [Algebra.Smooth k A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J) (hτ : IsMaxConstantPair' J B τ)
    (R : Type u) [CommRing R] [Algebra k R] [IsDomain R] [Algebra.Smooth k R]
    (ψ : (baseChangeFun k A).obj (Over.mk (specStruct k R)) ⟶ J)
    (ρ₀ : R →ₐ[k] k)
    (h₀ : evalAt (A' := A) ψ
      (constPtsMap (Algebra.ofId k A) (constPtsMap ρ₀ (𝟙 (Over.mk (specStruct k R))))) = 1) :
    ∃ S : Set (R →ₐ[k] k), (∀ f : R, f ≠ 0 → ∃ ρ ∈ S, ρ f ≠ 0) ∧
      ∀ ρ ∈ S, ∃ b : constPts B k,
        evalAt (A' := A) ψ
          (constPtsMap (Algebra.ofId k A) (constPtsMap ρ (𝟙 (Over.mk (specStruct k R))))) =
        evalAt (A' := A) τ (constPtsMap (Algebra.ofId k A) b) := by
  let w₀ := KLOS.AV.ptOfAlgHom ρ₀
  refine ⟨{ρ | KLOS.AV.CurveJoined (k := k) R w₀ (KLOS.AV.ptOfAlgHom ρ)}, ?_, ?_⟩
  · intro f hf
    obtain ⟨w, hj, hne⟩ := KLOS.AV.exists_dense_curveJoined R w₀ f hf
    obtain ⟨φ, rfl⟩ := exists_alg_of_pt w
    refine ⟨φ, hj, ?_⟩
    rwa [KLOS.AV.ptEval_ptOfAlgHom] at hne
  · intro ρ hρ
    rw [constPtsMap_id_eq_ptOfAlgHom] at h₀ ⊢
    obtain ⟨f, hf, Alb, _, _, _, lam, _, x, hx⟩ := curve_hom' J R ψ w₀ _ hρ h₀
    obtain ⟨N, hN, h, _, hh⟩ := lam_factor J B τ hτ f hf Alb lam
    obtain ⟨x', hx'⟩ := constPts_divisible_proof Alb k x N hN
    refine ⟨x' ≫ h, eq_of_map_eq f hf J _ _ ?_⟩
    rw [hx, ← hx', constPtsMap_pow, evalAt_pow_pt lam _ N hN, locPt_pow, hh x']
  

end KLOS.Descent

end
