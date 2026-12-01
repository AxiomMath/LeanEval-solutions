module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.Basic
public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherAutomorphismData

/-!
# Node `lf-A5b`: descent `SL → PSL`
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.LinearFlag

theorem descend_slStd (n : ℕ) (K : Type) [Field K] (t : Kˣ) (σ : K ≃+* K) (ε : ℕ) :
    descendAut n K (slStd n K t σ ε) =
      conjAut n K (diag1 n K t) * fieldAut n K σ * dualAut n K ^ ε := by
  simp only [slStd, map_mul, map_pow]
  rfl

theorem descend_conj (n : ℕ) (K : Type) [Field K] (c : SL n K) :
    descendAut n K (MulAut.conj c) = MulAut.conj (proj n K c) := by
  ext x
  obtain ⟨g, rfl⟩ := proj_surjective n K x
  rw [descendAut_proj]
  simp [MulAut.conj_apply, map_mul, map_inv]

theorem descend_twComm (n : ℕ) (K : Type) [Field K] (β : MulAut (SL n K)) (x : SL n K) :
    twComm (descendAut n K β) (proj n K x) = proj n K (twComm β x) := by
  simp only [twComm, descendAut_proj, map_mul, map_inv]

/-- A covering statement in `SL_n` descends to `PSL_n`. -/
theorem psl_cover_of_sl (n M : ℕ) (K : Type) [Field K] (β : Fin M → MulAut (SL n K))
    (h : ∀ g : SL n K, ∃ x : Fin M → SL n K,
      g = prodFin fun i => twComm (β i) (x i)) (g : projectiveSL n K) :
    ∃ x : Fin M → projectiveSL n K,
      g = prodFin fun i => twComm (descendAut n K (β i)) (x i) := by
  obtain ⟨g, rfl⟩ := proj_surjective n K g
  obtain ⟨x, hx⟩ := h g
  refine ⟨fun i => proj n K (x i), ?_⟩
  conv_lhs => rw [hx]
  simp only [prodFin, map_list_prod, List.map_ofFn, descend_twComm]
  rfl

end NikolovSegal.Quasisimple.LargeField.A
