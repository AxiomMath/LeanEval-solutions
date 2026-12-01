module

public import LeanEval.DirichletWeyl.WeylBoundDraft.Gamma0UnitLift
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.Complex.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.FiniteBoundaryDiagonal

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

variable {q : ℕ} [NeZero q]

/-- Integral translations supply all finite unipotents, including nonunit shifts. -/
theorem unipotent (K : ZMod q → ZMod q → ℂ) (κ : DirichletCharacter ℂ q)
    (hK : ∀ (γ : Gamma0 q) (c d : ZMod q),
      K (c * (γ.val 0 0 : ZMod q) + d * (γ.val 1 0 : ZMod q))
        (c * (γ.val 0 1 : ZMod q) + d * (γ.val 1 1 : ZMod q)) =
          K c d * κ (Gamma0Map q γ))
    (c d b : ZMod q) : K c (c * b + d) = K c d := by
  let g : SL(2, ℤ) := ⟨!![1, (b.val : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
  have hg : g ∈ Gamma0 q := by
    apply CongruenceSubgroup.Gamma0_mem.mpr
    simp [g]
  have h := hK ⟨g, hg⟩ c d
  simpa [g, Gamma0Map] using h

/-- Genuine Gamma0 covariance and its integral unipotents give the finite diagonal law. -/
theorem diagonal (K : ZMod q → ZMod q → ℂ) (κ : DirichletCharacter ℂ q)
    (hK : ∀ (γ : Gamma0 q) (c d : ZMod q),
      K (c * (γ.val 0 0 : ZMod q) + d * (γ.val 1 0 : ZMod q))
        (c * (γ.val 0 1 : ZMod q) + d * (γ.val 1 1 : ZMod q)) =
          K c d * κ (Gamma0Map q γ))
    (hU : ∀ (c d b : ZMod q), K c (c * b + d) = K c d)
    (u : (ZMod q)ˣ) (c d : ZMod q) :
    K ((u⁻¹ : (ZMod q)ˣ) * c) ((u : ZMod q) * d) = K c d * κ (u : ZMod q) := by
  obtain ⟨γ, hγ⟩ := Gamma0UnitLift.exists_lift q u
  have hc : (γ.val 1 0 : ZMod q) = 0 := γ.property
  have hd : (γ.val 1 1 : ZMod q) = (u : ZMod q) := hγ
  have hdet : (γ.val 0 0 : ZMod q) * (u : ZMod q) = 1 := by
    have h := γ.val.property
    rw [Matrix.det_fin_two] at h
    have h' := congrArg (Int.castRingHom (ZMod q)) h
    simpa [hc, hd] using h'
  have ha : (γ.val 0 0 : ZMod q) = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by
    calc
      _ = (γ.val 0 0 : ZMod q) * ((u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) := by simp
      _ = _ := by rw [← mul_assoc, hdet, one_mul]
  have h := hK γ c d
  rw [hc, hd, ha, hγ, mul_zero, add_zero] at h
  have he : c * (γ.val 0 1 : ZMod q) + d * (u : ZMod q) =
      (((u⁻¹ : (ZMod q)ˣ) : ZMod q) * c) * ((u : ZMod q) * (γ.val 0 1 : ZMod q)) +
        (u : ZMod q) * d := by
    have hi : (((u⁻¹ : (ZMod q)ˣ) : ZMod q) * c) *
        ((u : ZMod q) * (γ.val 0 1 : ZMod q)) = c * (γ.val 0 1 : ZMod q) := by
      calc
        _ = ((((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q)) * c) *
          (γ.val 0 1 : ZMod q) := by ring
        _ = _ := by simp
    rw [hi, mul_comm d]
  rw [mul_comm c, he, hU] at h
  exact h

end DirichletWeylBound.FiniteBoundaryDiagonal
