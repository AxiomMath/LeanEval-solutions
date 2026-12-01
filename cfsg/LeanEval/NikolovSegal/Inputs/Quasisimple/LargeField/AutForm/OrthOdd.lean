module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.AutForm.OrthDefs
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.AutForm.OrthCosets

/-!
# Coordinates for the odd-dimensional quadratic form

Index bookkeeping (`oE`, `oF`, `oZ`) and basic identities for `coordinateQuadOdd`, used for the
automorphism form of `PΩ_{2n+1}` (Nikolov–Segal, Annals 2007, §6).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

noncomputable section

open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open CFSG.ClassicalGroups.Orthogonal

variable (n : ℕ) (K : Type) [Field K]

/-- Index of `e_i` in `Fin (2n+1)`. -/
@[expose] def oE (i : Fin n) : Fin (2 * n + 1) := oddIndexEquiv n (.inl i)
@[expose] def oF (i : Fin n) : Fin (2 * n + 1) := oddIndexEquiv n (.inr (.inl i))
@[expose] def oZ : Fin (2 * n + 1) := oddIndexEquiv n (.inr (.inr ()))

theorem oE_injective : Function.Injective (oE n) := fun i j h => by
  have := (oddIndexEquiv n).injective h
  simpa using this

theorem oF_injective : Function.Injective (oF n) := fun i j h => by
  have := (oddIndexEquiv n).injective h
  simpa using this

theorem oE_ne_oF (i j : Fin n) : oE n i ≠ oF n j := fun h => by
  have := (oddIndexEquiv n).injective h
  simp at this

theorem oE_ne_oZ (i : Fin n) : oE n i ≠ oZ n := fun h => by
  have := (oddIndexEquiv n).injective h
  simp at this

theorem oF_ne_oZ (i : Fin n) : oF n i ≠ oZ n := fun h => by
  have := (oddIndexEquiv n).injective h
  simp at this

theorem oddQuad_apply (v : Fin (2 * n + 1) → K) :
    coordinateQuadOdd n K v = ∑ i : Fin n, v (oE n i) * v (oF n i) + v (oZ n) ^ 2 :=
  coordinateQuadOdd_apply n K v

theorem oddQuad_polar (x y : Fin (2 * n + 1) → K) :
    QuadraticMap.polar (coordinateQuadOdd n K) x y =
      ∑ i : Fin n, (x (oE n i) * y (oF n i) + x (oF n i) * y (oE n i)) +
        2 * (x (oZ n) * y (oZ n)) := by
  unfold QuadraticMap.polar
  rw [oddQuad_apply, oddQuad_apply, oddQuad_apply]
  simp only [Pi.add_apply]
  have h : ∀ i : Fin n, (x (oE n i) + y (oE n i)) * (x (oF n i) + y (oF n i)) -
      x (oE n i) * x (oF n i) - y (oE n i) * y (oF n i) =
      x (oE n i) * y (oF n i) + x (oF n i) * y (oE n i) := fun i => by ring
  calc _ = (∑ i : Fin n, ((x (oE n i) + y (oE n i)) * (x (oF n i) + y (oF n i)) -
        x (oE n i) * x (oF n i) - y (oE n i) * y (oF n i))) +
      ((x (oZ n) + y (oZ n)) ^ 2 - x (oZ n) ^ 2 - y (oZ n) ^ 2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
    _ = _ := by rw [Finset.sum_congr rfl fun i _ => h i]; ring

/-- The basis vector `e_i`. -/
@[expose] def oVecE (i : Fin n) : Fin (2 * n + 1) → K := Pi.single (oE n i) 1
@[expose] def oVecF (i : Fin n) : Fin (2 * n + 1) → K := Pi.single (oF n i) 1

theorem oddQuad_oVecE (i : Fin n) : coordinateQuadOdd n K (oVecE n K i) = 0 := by
  rw [oddQuad_apply]
  have h1 : ∀ j : Fin n, oVecE n K i (oE n j) * oVecE n K i (oF n j) = 0 := fun j => by
    simp [oVecE, Pi.single_apply, oE_ne_oF]
  rw [Finset.sum_eq_zero fun j _ => h1 j]
  simp [oVecE, Pi.single_apply, (oE_ne_oZ n i).symm]

theorem oddQuad_oVecF (i : Fin n) : coordinateQuadOdd n K (oVecF n K i) = 0 := by
  rw [oddQuad_apply]
  have h1 : ∀ j : Fin n, oVecF n K i (oE n j) * oVecF n K i (oF n j) = 0 := fun j => by
    simp [oVecF, Pi.single_apply, (oE_ne_oF n j i)]
  rw [Finset.sum_eq_zero fun j _ => h1 j]
  simp [oVecF, Pi.single_apply, (oF_ne_oZ n i).symm]

@[simp] theorem oVecE_oE (i j : Fin n) : oVecE n K i (oE n j) = if j = i then 1 else 0 := by
  simp [oVecE, Pi.single_apply, (oE_injective n).eq_iff]

@[simp] theorem oVecE_oF (i j : Fin n) : oVecE n K i (oF n j) = 0 := by
  simp [oVecE, Pi.single_apply, (oE_ne_oF n i j).symm]

@[simp] theorem oVecE_oZ (i : Fin n) : oVecE n K i (oZ n) = 0 := by
  simp [oVecE, Pi.single_apply, (oE_ne_oZ n i).symm]

@[simp] theorem oVecF_oF (i j : Fin n) : oVecF n K i (oF n j) = if j = i then 1 else 0 := by
  simp [oVecF, Pi.single_apply, (oF_injective n).eq_iff]

@[simp] theorem oVecF_oE (i j : Fin n) : oVecF n K i (oE n j) = 0 := by
  simp [oVecF, Pi.single_apply, oE_ne_oF n j i]

@[simp] theorem oVecF_oZ (i : Fin n) : oVecF n K i (oZ n) = 0 := by
  simp [oVecF, Pi.single_apply, (oF_ne_oZ n i).symm]

/-- The hyperbolic pair `(e_i, f_i)` of the odd model. -/
@[expose] def oddPair (i : Fin n) : HypPair (coordinateQuadOdd n K) where
  e := oVecE n K i
  f := oVecF n K i
  Q_e := oddQuad_oVecE n K i
  Q_f := oddQuad_oVecF n K i
  polar_ef := by
    rw [oddQuad_polar]
    simp

theorem oddPair_orth {i j : Fin n} (h : i ≠ j) : (oddPair n K i).Orth (oddPair n K j) where
  ee := by
    rw [oddQuad_polar]
    simp [oddPair]
  ef := by
    rw [oddQuad_polar]
    simp [oddPair]
    intro k
    exact h k.symm
  fe := by
    rw [oddQuad_polar]
    simp [oddPair]
    intro k
    exact h k.symm
  ff := by
    rw [oddQuad_polar]
    simp [oddPair]

variable {n K}

theorem oddQuad_polar_oVecE (i : Fin n) (x : Fin (2 * n + 1) → K) :
    QuadraticMap.polar (coordinateQuadOdd n K) (oVecE n K i) x = x (oF n i) := by
  rw [oddQuad_polar]
  simp

theorem oddQuad_polar_oVecF (i : Fin n) (x : Fin (2 * n + 1) → K) :
    QuadraticMap.polar (coordinateQuadOdd n K) (oVecF n K i) x = x (oE n i) := by
  rw [oddQuad_polar]
  simp

theorem oddQuad_oVecE_add_smul (i : Fin n) (c : K) :
    coordinateQuadOdd n K (oVecE n K i + c • oVecF n K i) = c := by
  rw [oddQuad_apply]
  have : ∀ j : Fin n, (oVecE n K i + c • oVecF n K i) (oE n j) *
      (oVecE n K i + c • oVecF n K i) (oF n j) = if j = i then c else 0 := by
    intro j
    by_cases h : j = i <;> simp [h]
  rw [Finset.sum_congr rfl fun j _ => this j]
  simp

theorem oddQuad_polar_v (i : Fin n) (c : K) (y : Fin (2 * n + 1) → K) :
    QuadraticMap.polar (coordinateQuadOdd n K) (oVecE n K i + c • oVecF n K i) y =
      y (oF n i) + c * y (oE n i) := by
  rw [oddQuad_polar]
  have : ∀ j : Fin n, ((oVecE n K i + c • oVecF n K i) (oE n j) * y (oF n j) +
      (oVecE n K i + c • oVecF n K i) (oF n j) * y (oE n j)) =
      if j = i then y (oF n j) + c * y (oE n j) else 0 := by
    intro j
    by_cases h : j = i <;> simp [h]
  rw [Finset.sum_congr rfl fun j _ => this j]
  simp

/-- `h = s₁ s_ν` acts diagonally. -/
theorem oddH_apply [Invertible (2 : K)] {ν : K} (hν0 : ν ≠ 0) (i : Fin n)
    (x : Fin (2 * n + 1) → K) :
    (reflect (coordinateQuadOdd n K) (oVecE n K i + (1 : K) • oVecF n K i) *
      reflect (coordinateQuadOdd n K) (oVecE n K i + ν • oVecF n K i)) x =
    x + ((ν - 1) * x (oE n i)) • oVecE n K i + ((ν⁻¹ - 1) * x (oF n i)) • oVecF n K i := by
  have h1 : coordinateQuadOdd n K (oVecE n K i + (1 : K) • oVecF n K i) = 1 :=
    oddQuad_oVecE_add_smul i 1
  have hν : coordinateQuadOdd n K (oVecE n K i + ν • oVecF n K i) = ν :=
    oddQuad_oVecE_add_smul i ν
  have hs₁ : ∀ y, reflect (coordinateQuadOdd n K) (oVecE n K i + (1 : K) • oVecF n K i) y =
      y - (QuadraticMap.polar (coordinateQuadOdd n K) (oVecE n K i + (1 : K) • oVecF n K i) y /
        coordinateQuadOdd n K (oVecE n K i + (1 : K) • oVecF n K i)) •
        (oVecE n K i + (1 : K) • oVecF n K i) :=
    reflect_apply (by rw [h1]; exact one_ne_zero)
  have hsν : ∀ y, reflect (coordinateQuadOdd n K) (oVecE n K i + ν • oVecF n K i) y =
      y - (QuadraticMap.polar (coordinateQuadOdd n K) (oVecE n K i + ν • oVecF n K i) y /
        coordinateQuadOdd n K (oVecE n K i + ν • oVecF n K i)) •
        (oVecE n K i + ν • oVecF n K i) :=
    reflect_apply (by rw [hν]; exact hν0)
  rw [LinearEquiv.mul_apply, hs₁, hsν, h1, hν, oddQuad_polar_v, oddQuad_polar_v]
  funext a
  by_cases haE : a = oE n i
  · subst haE
    simp
    field_simp
    ring
  by_cases haF : a = oF n i
  · subst haF
    simp
    field_simp
    ring
  · simp [haE, haF, oVecE, oVecF, Pi.single_apply, Ne.symm haE, Ne.symm haF]


theorem oddH_diag [Invertible (2 : K)] {ν : K} (hν0 : ν ≠ 0) (i0 : Fin n) (j i : Fin (2 * n + 1))
    (hij : i ≠ j) :
    (reflect (coordinateQuadOdd n K) (oVecE n K i0 + (1 : K) • oVecF n K i0) *
      reflect (coordinateQuadOdd n K) (oVecE n K i0 + ν • oVecF n K i0))
      (Pi.single j 1) i = 0 := by
  rw [oddH_apply hν0 i0]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h0 : (Pi.single j (1 : K) : Fin (2 * n + 1) → K) i = 0 := Pi.single_eq_of_ne hij _
  have h1 : oVecE n K i0 i * (Pi.single j (1 : K) : Fin (2 * n + 1) → K) (oE n i0) = 0 := by
    by_cases h : i = oE n i0
    · subst h
      have : oE n i0 ≠ j := hij
      simp [Pi.single_apply, this]
    · simp [oVecE, Pi.single_apply, h]
  have h2 : oVecF n K i0 i * (Pi.single j (1 : K) : Fin (2 * n + 1) → K) (oF n i0) = 0 := by
    by_cases h : i = oF n i0
    · subst h
      have : oF n i0 ≠ j := hij
      simp [Pi.single_apply, this]
    · simp [oVecF, Pi.single_apply, h]
  rw [h0]
  linear_combination (ν - 1) * h1 + (ν⁻¹ - 1) * h2

end

end NikolovSegal.Quasisimple.LargeField.AutForm
