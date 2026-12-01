module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.PSL2
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Frame
public import CFSG.LocalAnalysis.ComponentInitial.CentralSL2Semilinear

/-!
# Node family `lf-A1`: `PSL_2(K)` over large fields

`pr : SL(2,K) →* PSL2 K`; `a1Root sg c = pr (upper/lower c)`.  Standard class `psl2Std`
(`pglAction diag(t,1) * psl2FieldAut σ`, `AutForm.PSL2`) acts by `up c ↦ up (t σ c)`,
`low c ↦ low (t⁻¹ σ c)`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.A1

open CFSG.GorensteinWalter CFSG.ComponentClassification.CatalogueSchreierLinearTwo
  CFSG.LocalAnalysis.ComponentInitial NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.AutForm

variable {K : Type} [Field K]

/-- Projection `SL₂ → PSL₂`. -/
@[expose] def pr (K : Type) [Field K] : Matrix.SpecialLinearGroup (Fin 2) K →* PSL2 K := QuotientGroup.mk' (Subgroup.center _)

/-- `up c` (`sg = false`) / `low c` (`sg = true`). -/
@[expose] def a1Root (K : Type) [Field K] (sg : Bool) (c : K) : PSL2 K :=
  pr K (if sg then sl2Lower K c else sl2Upper K c)

theorem toPGL_pr (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL (pr K g) =
      Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL g) :=
  Matrix.ProjectiveSpecialLinearGroup.toPGL_mk g

theorem a1Root_add (sg : Bool) (c c' : K) :
    a1Root K sg (c + c') = a1Root K sg c * a1Root K sg c' := by
  unfold a1Root
  rw [← map_mul]
  cases sg
  · simp only [Bool.false_eq_true, if_false]; rw [sl2Upper_add]
  · simp only [if_true]; rw [sl2Lower_add]

theorem a1Root_zero (sg : Bool) : a1Root K sg 0 = 1 := by
  unfold a1Root
  cases sg
  · simp only [Bool.false_eq_true, if_false]; rw [sl2Upper_zero, map_one]
  · simp only [if_true]; rw [sl2Lower_zero, map_one]

theorem a1Root_neg (sg : Bool) (c : K) : (a1Root K sg c)⁻¹ = a1Root K sg (-c) := by
  rw [inv_eq_iff_mul_eq_one, ← a1Root_add, add_neg_cancel, a1Root_zero]

theorem a1Root_prod (sg : Bool) : ∀ {n : ℕ} (f : Fin n → K),
    prodFin (fun i => a1Root K sg (f i)) = a1Root K sg (∑ i, f i)
  | 0, f => by simp [prodFin, a1Root_zero]
  | n + 1, f => by
    have ih := a1Root_prod sg (fun i : Fin n => f i.succ)
    simp only [prodFin, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, a1Root_add] at ih ⊢
    rw [ih]

theorem a1_conj [Finite K] (t : Kˣ) (σ : K ≃+* K) (U V : Matrix.SpecialLinearGroup (Fin 2) K)
    (h : (diagonalGL K t : Matrix.GeneralLinearGroup (Fin 2) K) *
        Matrix.GeneralLinearGroup.map σ.toRingHom (Matrix.SpecialLinearGroup.toGL U) =
      Matrix.SpecialLinearGroup.toGL V * (diagonalGL K t : Matrix.GeneralLinearGroup (Fin 2) K)) :
    (pglAction K (Matrix.ProjGenLinGroup.mk (diagonalGL K t)) * psl2FieldAut K σ) (pr K U) =
      pr K V := by
  apply Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  rw [MulAut.mul_apply, toPGL_pglAction, psl2FieldAut_toPGL, toPGL_pr, toPGL_pr,
    pgl2FieldAut_apply]
  change Matrix.ProjGenLinGroup.mk (diagonalGL K t) *
    pgl2RingEquiv σ (QuotientGroup.mk' (Subgroup.center _) (Matrix.SpecialLinearGroup.toGL U)) *
      (Matrix.ProjGenLinGroup.mk (diagonalGL K t))⁻¹ = _
  rw [pgl2RingEquiv_mk]
  change QuotientGroup.mk' (Subgroup.center _) (diagonalGL K t) *
    QuotientGroup.mk' (Subgroup.center _)
      (Matrix.GeneralLinearGroup.map σ.toRingHom (Matrix.SpecialLinearGroup.toGL U)) *
    (QuotientGroup.mk' (Subgroup.center _) (diagonalGL K t))⁻¹ = _
  rw [← map_inv, ← map_mul, ← map_mul, h, mul_inv_cancel_right]
  rfl

theorem a1_act [Finite K] (γ : MulAut (PSL2 K)) (hγ : γ ∈ psl2Std K) (sg : Bool) :
    ∃ μ : K, μ ≠ 0 ∧ ∃ φ : K ≃+* K, ∀ c, γ (a1Root K sg c) = a1Root K sg (μ * φ c) := by
  obtain ⟨t, σ, rfl⟩ := hγ
  cases sg
  · refine ⟨(t : K), Units.ne_zero _, σ, fun c => ?_⟩
    simp only [a1Root, Bool.false_eq_true, if_false]
    apply a1_conj
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonalGL, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨((t⁻¹ : Kˣ) : K), Units.ne_zero _, σ, fun c => ?_⟩
    simp only [a1Root, if_true]
    apply a1_conj
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonalGL, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp

end NikolovSegal.Quasisimple.LargeField.A1
