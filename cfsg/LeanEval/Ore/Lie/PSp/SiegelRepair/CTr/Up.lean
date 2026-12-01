module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Defs
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Move

/-!
# `CTrans`: reduction of the Levi part to `1` by an `up(B₀)` move
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

lemma block_up_move21 (C B B₀ : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) :
    (spUp B₀ * (spLow C * spLev A * spUp B) * spUp (-B₀)).toBlocks₂₁ =
      C * (A : Matrix (Fin n) (Fin n) K) := by
  simp only [spUp, spLow, spLev, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₁]
  simp [Matrix.add_mul, Matrix.mul_assoc]

/-- an `up(B₀)` move killing the Levi part keeps `C ≠ 0` and produces `SiegelData0` with `A = 1` -/
lemma data0_up [Finite K] {g : GL (Fin n ⊕ Fin n) K} (hg : g ∈ StatedSp n K)
    {C B : Matrix (Fin n) (Fin n) K} {A : GL (Fin n) K} (hD : SiegelData0 g C B A) (hC : C ≠ 0)
    {B₀ : Matrix (Fin n) (Fin n) K} (hB₀ : B₀ᵀ = B₀)
    (h1 : (1 + B₀ * C) * (A : Matrix (Fin n) (Fin n) K) = 1) :
    ∃ C' B' : Matrix (Fin n) (Fin n) K, C' ≠ 0 ∧ SiegelData0 g C' B' (1 : GL (Fin n) K) := by
  obtain ⟨-, -, -, k0, hk⟩ := hD
  set k : StatedSp n K := spGL (uU B₀) (isSp_uU hB₀) * k0 with hkdef
  have hM : ((((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
      ((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      spUp B₀ * (spLow C * spLev A * spUp B) * spUp (-B₀) := by
    rw [hkdef, conj_coe, Units.val_mul, Units.val_mul, hk]
    have : (((spGL (uU B₀) (isSp_uU hB₀) : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ :
        GL (Fin n ⊕ Fin n) K) = ((spGL (uU (-B₀)) (isSp_uU (by simp [hB₀])) : StatedSp n K) :
        GL (Fin n ⊕ Fin n) K) := by
      have := congrArg (fun x : StatedSp n K => (x : GL (Fin n ⊕ Fin n) K)) (spGL_uU_inv hB₀)
      simpa using this
    rw [this]
    rfl
  have hsp : IsSp (spUp B₀ * (spLow C * spLev A * spUp B) * spUp (-B₀)) := by
    rw [← hM]
    have := isSp_of_mem (k * ⟨g, hg⟩ * k⁻¹)
    simpa using this
  have h11 : (spUp B₀ * (spLow C * spLev A * spUp B) * spUp (-B₀)).toBlocks₁₁ = 1 := by
    rw [block_up_move, h1]
  obtain ⟨C', B', hC', hB', hform⟩ := siegel_form_of_sp hsp (by rw [h11]; simp)
  rw [h11] at hform
  have h21 : (spUp B₀ * (spLow C * spLev A * spUp B) * spUp (-B₀)).toBlocks₂₁ =
      C * (A : Matrix (Fin n) (Fin n) K) := block_up_move21 C B B₀ A
  refine ⟨C', B', ?_, hC', hB', by simp, k, ?_⟩
  · intro h0
    rw [hform, h0] at h21
    simp [spLow, spUp, Matrix.fromBlocks_multiply] at h21
    have hu : IsUnit (A : Matrix (Fin n) (Fin n) K).det := by
      exact (Matrix.isUnit_iff_isUnit_det _).1 A.isUnit
    have : C = 0 := by
      have i1 : (A : Matrix (Fin n) (Fin n) K) * (A : Matrix (Fin n) (Fin n) K)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ hu
      calc C = C * (A * (A : Matrix (Fin n) (Fin n) K)⁻¹) := by rw [i1, Matrix.mul_one]
        _ = 0 := by rw [← Matrix.mul_assoc, ← h21]; simp
    exact hC this
  · rw [hM, hform]
    simp [spLev, Matrix.fromBlocks_one]

end CFSG.LeanEval.Ore
