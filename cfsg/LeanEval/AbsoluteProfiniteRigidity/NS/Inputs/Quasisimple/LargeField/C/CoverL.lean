module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.Act
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.Assembly
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.CoverUtil

/-!
# Node `lf-C5`: the Levi `SL_n` is covered, from `A.sl_core` pushed along `d`
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.C

open Matrix CFSG.Open NikolovSegal.Quasisimple.Width.Sp
open NikolovSegal.Quasisimple.LargeField.A (CoverSet)

theorem sp_slStd_one (n : ℕ) (K : Type) [Field K] (σ : K ≃+* K) :
    A.slStd n K 1 σ 0 = A.slFld σ := by
  have h1 : A.diag1 n K 1 = 1 := by
    apply Units.ext
    ext i j
    simp [A.diag1, A.diagGL, Matrix.diagonal_apply, Matrix.one_apply]
  have h2 : CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation n K (A.diag1 n K 1) = 1 := by
    apply MulEquiv.ext
    intro g
    apply Subtype.ext
    rw [CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation_matrix, h1]
    simp
  simp [A.slStd, h2]

theorem sp_coverL : ∃ K₀ L : ℕ, ∀ (n : ℕ), 3 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (μ : Fin L → Kˣ) (σ : Fin L → (K ≃+* K)), ∃ c : Fin L → StatedSp n K,
      CoverSet (Set.range (leviSL n K)) Set.univ
        (fun i => MulAut.conj (c i) * spStd n K (μ i) (σ i)) := by
  obtain ⟨K₀, M, h⟩ := A.sl_core
  refine ⟨K₀, M, fun n hn K _ _ hK μ σ => ?_⟩
  obtain ⟨c, hc⟩ := h n hn K hK (fun _ => 1) σ (fun _ => 0) (fun _ => Nat.zero_le _)
  have hcov : CoverSet (Set.univ : Set (Matrix.SpecialLinearGroup (Fin n) K)) Set.univ
      (fun i => MulAut.conj (c i) * A.slStd n K 1 (σ i) 0) := fun g _ => by
    obtain ⟨x, hx⟩ := hc g
    exact ⟨x, fun _ => trivial, by simpa using hx⟩
  have hm := hcov.map (leviSL n K)
    (β' := fun i => MulAut.conj (leviSL n K (c i)) * spStd n K (μ i) (σ i)) (fun i x => by
      simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, sp_spStd_leviSL,
        sp_slStd_one])
  refine ⟨fun i => leviSL n K (c i), fun g hg => ?_⟩
  obtain ⟨a, rfl⟩ := hg
  exact hm _ ⟨a, trivial, rfl⟩ |>.imp fun x hx => ⟨fun _ => trivial, hx.2⟩

end NikolovSegal.Quasisimple.LargeField.C
