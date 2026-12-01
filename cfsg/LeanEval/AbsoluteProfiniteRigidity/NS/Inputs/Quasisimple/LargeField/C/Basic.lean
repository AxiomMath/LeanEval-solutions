module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Sp.Bruhat
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Layers
public import CFSG.LocalAnalysis.ComponentInitial.SymplecticHigherGeneration

/-!
# `Sp_{2n}(K)`: standard automorphisms and the Siegel unipotent sets (node family `lf-C`)

`dMu μ = diag(1_n, μ·1_n) ∈ GSp_{2n}(K)`; the standard automorphisms of `Sp_{2n}(K)` are
`spStd μ σ = conjSp (dMu μ) * fieldSp σ`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.C

open Matrix CFSG.Open NikolovSegal.Quasisimple.Width.Sp
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher

variable {n : ℕ} {K : Type} [Field K]

/-- The matrix `diag(1, μ)`. -/
@[expose] def dmMat (n : ℕ) (K : Type) [Field K] (μ : K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  fromBlocks 1 0 0 (μ • 1)

/-- `diag(1, μ)` as an element of `GL_{2n}(K)`. -/
@[expose] def dMuGL (n : ℕ) (K : Type) [Field K] (μ : Kˣ) : GL (Fin n ⊕ Fin n) K :=
  ⟨dmMat n K μ, dmMat n K ((μ⁻¹ : Kˣ) : K),
    by
      simp only [dmMat]; rw [fromBlocks_multiply]
      simp [smul_smul, fromBlocks_one],
    by
      simp only [dmMat]; rw [fromBlocks_multiply]
      simp [smul_smul, fromBlocks_one]⟩

theorem dMuGL_spec (μ : Kˣ) :
    ((dMuGL n K μ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)ᵀ * formJ n K *
      (dMuGL n K μ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = (μ : K) • formJ n K := by
  simp only [dMuGL, dmMat, formJ]
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [smul_smul]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

theorem dMuGL_mem (μ : Kˣ) : dMuGL n K μ ∈ gsp n K := ⟨μ, dMuGL_spec μ⟩

/-- `diag(1, μ) ∈ GSp`. -/
@[expose] def dMu (n : ℕ) (K : Type) [Field K] (μ : Kˣ) : gsp n K := ⟨dMuGL n K μ, dMuGL_mem μ⟩

theorem dMu_multiplier [NeZero n] (μ : Kˣ) : multiplier n K (dMu n K μ) = μ :=
  multiplier_eq _ (dMuGL_spec μ)

/-- Standard automorphisms of `Sp_{2n}(K)`. -/
@[expose] def spStd (n : ℕ) (K : Type) [Field K] (μ : Kˣ) (σ : K ≃+* K) : MulAut (StatedSp n K) :=
  conjSp n K (dMu n K μ) * fieldSp n K σ

/-- The scalar matrix `l · 1` in `GL_n(K)`. -/
@[expose] def sclGL (n : ℕ) (K : Type) [Field K] (l : Kˣ) : GL (Fin n) K :=
  ⟨(l : K) • 1, ((l⁻¹ : Kˣ) : K) • 1, by simp [smul_smul], by simp [smul_smul]⟩

/-- The Siegel Levi `SL_n(K)` inside `Sp_{2n}(K)`. -/
@[expose] def leviSL (n : ℕ) (K : Type) [Field K] : Matrix.SpecialLinearGroup (Fin n) K →* StatedSp n K :=
  dSp.comp Matrix.SpecialLinearGroup.toGL

/-- `P = {u(T)}`. -/
@[expose] def Pset (n : ℕ) (K : Type) [Field K] : Set (StatedSp n K) :=
  {g | ∃ (T : Matrix (Fin n) (Fin n) K) (h : Tᵀ = T), g = uSp T h}

/-- `P⁻ = {l(T)}`. -/
@[expose] def Pmset (n : ℕ) (K : Type) [Field K] : Set (StatedSp n K) :=
  {g | ∃ (T : Matrix (Fin n) (Fin n) K) (h : Tᵀ = T), g = lSp T h}

end NikolovSegal.Quasisimple.LargeField.C
