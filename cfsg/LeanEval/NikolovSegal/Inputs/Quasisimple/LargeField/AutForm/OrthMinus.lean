module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.AutForm.OrthDefs
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.AutForm.OrthCosets

/-!
# Coordinates and reflections for the minus-type quadratic form

Index bookkeeping (`mE`, `mF`, `mT0`, `mT1`) and reflection computations for
`coordinateQuadMinus` used to analyse automorphisms of `PΩ^-` over finite fields
(Nikolov–Segal, Annals 2007, §6).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open CFSG.ClassicalGroups.Orthogonal

noncomputable section

variable (n : ℕ) (hn1 : 1 ≤ n) (K : Type) [Field K] (b c : K)

@[expose] def mE (i : Fin (n - 1)) : Fin (2 * n) := minusIndexEquiv n hn1 (.inl i)
@[expose] def mF (i : Fin (n - 1)) : Fin (2 * n) := minusIndexEquiv n hn1 (.inr (.inl i))
@[expose] def mT0 : Fin (2 * n) := minusIndexEquiv n hn1 (.inr (.inr 0))
@[expose] def mT1 : Fin (2 * n) := minusIndexEquiv n hn1 (.inr (.inr 1))

variable {n}

theorem mE_injective : Function.Injective (mE n hn1) := fun i j h => by
  have := (minusIndexEquiv n hn1).injective h
  simpa using this

theorem mF_injective : Function.Injective (mF n hn1) := fun i j h => by
  have := (minusIndexEquiv n hn1).injective h
  simpa using this

theorem mE_ne_mF (i j : Fin (n - 1)) : mE n hn1 i ≠ mF n hn1 j := fun h => by
  have := (minusIndexEquiv n hn1).injective h
  simp at this

theorem mE_ne_mT0 (i : Fin (n - 1)) : mE n hn1 i ≠ mT0 n hn1 := fun h => by
  have := (minusIndexEquiv n hn1).injective h
  simp at this

theorem mE_ne_mT1 (i : Fin (n - 1)) : mE n hn1 i ≠ mT1 n hn1 := fun h => by
  have := (minusIndexEquiv n hn1).injective h
  simp at this

theorem mF_ne_mT0 (i : Fin (n - 1)) : mF n hn1 i ≠ mT0 n hn1 := fun h => by
  have := (minusIndexEquiv n hn1).injective h
  simp at this

theorem mF_ne_mT1 (i : Fin (n - 1)) : mF n hn1 i ≠ mT1 n hn1 := fun h => by
  have := (minusIndexEquiv n hn1).injective h
  simp at this

theorem mT0_ne_mT1 : mT0 n hn1 ≠ mT1 n hn1 := fun h => by
  have := (minusIndexEquiv n hn1).injective h
  simp at this

theorem minusQuad_apply (v : Fin (2 * n) → K) :
    coordinateQuadMinus n K hn1 b c v = ∑ i : Fin (n - 1), v (mE n hn1 i) * v (mF n hn1 i) +
      (v (mT0 n hn1) ^ 2 + b * v (mT0 n hn1) * v (mT1 n hn1) + c * v (mT1 n hn1) ^ 2) := by
  rw [coordinateQuadMinus_apply]
  simp only [mE, mF, mT0, mT1]
  ring


theorem minusQuad_polar (x y : Fin (2 * n) → K) :
    QuadraticMap.polar (coordinateQuadMinus n K hn1 b c) x y =
      ∑ i : Fin (n - 1), (x (mE n hn1 i) * y (mF n hn1 i) + x (mF n hn1 i) * y (mE n hn1 i)) +
        (2 * x (mT0 n hn1) * y (mT0 n hn1) +
          b * (x (mT0 n hn1) * y (mT1 n hn1) + x (mT1 n hn1) * y (mT0 n hn1)) +
          2 * c * x (mT1 n hn1) * y (mT1 n hn1)) := by
  unfold QuadraticMap.polar
  rw [minusQuad_apply, minusQuad_apply, minusQuad_apply]
  simp only [Pi.add_apply]
  have h : ∀ i : Fin (n - 1),
      (x (mE n hn1 i) + y (mE n hn1 i)) * (x (mF n hn1 i) + y (mF n hn1 i)) -
      x (mE n hn1 i) * x (mF n hn1 i) - y (mE n hn1 i) * y (mF n hn1 i) =
      x (mE n hn1 i) * y (mF n hn1 i) + x (mF n hn1 i) * y (mE n hn1 i) := fun i => by ring
  have hs := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => h i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hs
  linear_combination hs

@[expose] def mVecE (i : Fin (n - 1)) : Fin (2 * n) → K := Pi.single (mE n hn1 i) 1
@[expose] def mVecF (i : Fin (n - 1)) : Fin (2 * n) → K := Pi.single (mF n hn1 i) 1
@[expose] def mVecT : Fin (2 * n) → K := Pi.single (mT0 n hn1) 1

@[simp] theorem mVecE_mE (i j : Fin (n - 1)) :
    mVecE hn1 K i (mE n hn1 j) = if j = i then 1 else 0 := by
  simp [mVecE, Pi.single_apply, (mE_injective hn1).eq_iff]

@[simp] theorem mVecE_mF (i j : Fin (n - 1)) : mVecE hn1 K i (mF n hn1 j) = 0 := by
  simp [mVecE, Pi.single_apply, (mE_ne_mF hn1 i j).symm]

@[simp] theorem mVecE_mT0 (i : Fin (n - 1)) : mVecE hn1 K i (mT0 n hn1) = 0 := by
  simp [mVecE, Pi.single_apply, (mE_ne_mT0 hn1 i).symm]

@[simp] theorem mVecE_mT1 (i : Fin (n - 1)) : mVecE hn1 K i (mT1 n hn1) = 0 := by
  simp [mVecE, Pi.single_apply, (mE_ne_mT1 hn1 i).symm]

@[simp] theorem mVecF_mF (i j : Fin (n - 1)) :
    mVecF hn1 K i (mF n hn1 j) = if j = i then 1 else 0 := by
  simp [mVecF, Pi.single_apply, (mF_injective hn1).eq_iff]

@[simp] theorem mVecF_mE (i j : Fin (n - 1)) : mVecF hn1 K i (mE n hn1 j) = 0 := by
  simp [mVecF, Pi.single_apply, mE_ne_mF hn1 j i]

@[simp] theorem mVecF_mT0 (i : Fin (n - 1)) : mVecF hn1 K i (mT0 n hn1) = 0 := by
  simp [mVecF, Pi.single_apply, (mF_ne_mT0 hn1 i).symm]

@[simp] theorem mVecF_mT1 (i : Fin (n - 1)) : mVecF hn1 K i (mT1 n hn1) = 0 := by
  simp [mVecF, Pi.single_apply, (mF_ne_mT1 hn1 i).symm]

@[simp] theorem mVecT_mT0 : mVecT hn1 K (mT0 n hn1) = 1 := by simp [mVecT]

@[simp] theorem mVecT_mT1 : mVecT hn1 K (mT1 n hn1) = 0 := by
  simp [mVecT, Pi.single_apply, (mT0_ne_mT1 hn1).symm]

@[simp] theorem mVecT_mE (i : Fin (n - 1)) : mVecT hn1 K (mE n hn1 i) = 0 := by
  simp [mVecT, Pi.single_apply, mE_ne_mT0 hn1 i]

@[simp] theorem mVecT_mF (i : Fin (n - 1)) : mVecT hn1 K (mF n hn1 i) = 0 := by
  simp [mVecT, Pi.single_apply, mF_ne_mT0 hn1 i]

theorem minusQuad_mVecE (i : Fin (n - 1)) :
    coordinateQuadMinus n K hn1 b c (mVecE hn1 K i) = 0 := by
  rw [minusQuad_apply]
  have h1 : ∀ j : Fin (n - 1), mVecE hn1 K i (mE n hn1 j) * mVecE hn1 K i (mF n hn1 j) = 0 :=
    fun j => by simp
  rw [Finset.sum_eq_zero fun j _ => h1 j]
  simp

theorem minusQuad_mVecF (i : Fin (n - 1)) :
    coordinateQuadMinus n K hn1 b c (mVecF hn1 K i) = 0 := by
  rw [minusQuad_apply]
  have h1 : ∀ j : Fin (n - 1), mVecF hn1 K i (mE n hn1 j) * mVecF hn1 K i (mF n hn1 j) = 0 :=
    fun j => by simp
  rw [Finset.sum_eq_zero fun j _ => h1 j]
  simp

/-- The hyperbolic pair `(e_i, f_i)` of the minus model. -/
@[expose] def minusPair (i : Fin (n - 1)) : HypPair (coordinateQuadMinus n K hn1 b c) where
  e := mVecE hn1 K i
  f := mVecF hn1 K i
  Q_e := minusQuad_mVecE hn1 K b c i
  Q_f := minusQuad_mVecF hn1 K b c i
  polar_ef := by
    rw [minusQuad_polar]
    simp

theorem minusPair_orth {i j : Fin (n - 1)} (h : i ≠ j) :
    (minusPair hn1 K b c i).Orth (minusPair hn1 K b c j) where
  ee := by
    rw [minusQuad_polar]
    simp [minusPair]
  ef := by
    rw [minusQuad_polar]
    simp [minusPair]
    intro k
    exact h k.symm
  fe := by
    rw [minusQuad_polar]
    simp [minusPair]
    intro k
    exact h k.symm
  ff := by
    rw [minusQuad_polar]
    simp [minusPair]


theorem minusQuad_polar_v (i : Fin (n - 1)) (cc : K) (y : Fin (2 * n) → K) :
    QuadraticMap.polar (coordinateQuadMinus n K hn1 b c) (mVecE hn1 K i + cc • mVecF hn1 K i) y =
      y (mF n hn1 i) + cc * y (mE n hn1 i) := by
  rw [minusQuad_polar]
  have : ∀ j : Fin (n - 1), ((mVecE hn1 K i + cc • mVecF hn1 K i) (mE n hn1 j) * y (mF n hn1 j) +
      (mVecE hn1 K i + cc • mVecF hn1 K i) (mF n hn1 j) * y (mE n hn1 j)) =
      if j = i then y (mF n hn1 j) + cc * y (mE n hn1 j) else 0 := by
    intro j
    by_cases h : j = i <;> simp [h]
  rw [Finset.sum_congr rfl fun j _ => this j]
  simp

theorem minusQuad_vec_add_smul (i : Fin (n - 1)) (cc : K) :
    coordinateQuadMinus n K hn1 b c (mVecE hn1 K i + cc • mVecF hn1 K i) = cc := by
  rw [minusQuad_apply]
  have : ∀ j : Fin (n - 1), (mVecE hn1 K i + cc • mVecF hn1 K i) (mE n hn1 j) *
      (mVecE hn1 K i + cc • mVecF hn1 K i) (mF n hn1 j) = if j = i then cc else 0 := by
    intro j
    by_cases h : j = i <;> simp [h]
  rw [Finset.sum_congr rfl fun j _ => this j]
  simp

theorem minusQuad_mVecT : coordinateQuadMinus n K hn1 b c (mVecT hn1 K) = 1 := by
  rw [minusQuad_apply]
  have h1 : ∀ j : Fin (n - 1), mVecT hn1 K (mE n hn1 j) * mVecT hn1 K (mF n hn1 j) = 0 :=
    fun j => by simp
  rw [Finset.sum_eq_zero fun j _ => h1 j]
  simp

theorem minusQuad_polar_T (y : Fin (2 * n) → K) :
    QuadraticMap.polar (coordinateQuadMinus n K hn1 b c) (mVecT hn1 K) y =
      2 * y (mT0 n hn1) + b * y (mT1 n hn1) := by
  rw [minusQuad_polar]
  rw [Finset.sum_eq_zero fun j _ => by simp]
  simp

theorem minusH_apply [Invertible (2 : K)] {ν : K} (hν0 : ν ≠ 0) (i : Fin (n - 1))
    (x : Fin (2 * n) → K) :
    (reflect (coordinateQuadMinus n K hn1 b c) (mVecE hn1 K i + (1 : K) • mVecF hn1 K i) *
      reflect (coordinateQuadMinus n K hn1 b c) (mVecE hn1 K i + ν • mVecF hn1 K i)) x =
    x + ((ν - 1) * x (mE n hn1 i)) • mVecE hn1 K i +
      ((ν⁻¹ - 1) * x (mF n hn1 i)) • mVecF hn1 K i := by
  have h1 : coordinateQuadMinus n K hn1 b c (mVecE hn1 K i + (1 : K) • mVecF hn1 K i) = 1 :=
    minusQuad_vec_add_smul hn1 K b c i 1
  have hν : coordinateQuadMinus n K hn1 b c (mVecE hn1 K i + ν • mVecF hn1 K i) = ν :=
    minusQuad_vec_add_smul hn1 K b c i ν
  have hs₁ : ∀ y, reflect (coordinateQuadMinus n K hn1 b c)
      (mVecE hn1 K i + (1 : K) • mVecF hn1 K i) y =
      y - (QuadraticMap.polar (coordinateQuadMinus n K hn1 b c)
        (mVecE hn1 K i + (1 : K) • mVecF hn1 K i) y /
        coordinateQuadMinus n K hn1 b c (mVecE hn1 K i + (1 : K) • mVecF hn1 K i)) •
        (mVecE hn1 K i + (1 : K) • mVecF hn1 K i) :=
    reflect_apply (by rw [h1]; exact one_ne_zero)
  have hsν : ∀ y, reflect (coordinateQuadMinus n K hn1 b c) (mVecE hn1 K i + ν • mVecF hn1 K i) y =
      y - (QuadraticMap.polar (coordinateQuadMinus n K hn1 b c)
        (mVecE hn1 K i + ν • mVecF hn1 K i) y /
        coordinateQuadMinus n K hn1 b c (mVecE hn1 K i + ν • mVecF hn1 K i)) •
        (mVecE hn1 K i + ν • mVecF hn1 K i) :=
    reflect_apply (by rw [hν]; exact hν0)
  rw [LinearEquiv.mul_apply, hs₁, hsν, h1, hν, minusQuad_polar_v, minusQuad_polar_v]
  funext a
  by_cases haE : a = mE n hn1 i
  · subst haE
    simp
    field_simp
    ring
  by_cases haF : a = mF n hn1 i
  · subst haF
    simp
    field_simp
    ring
  · simp [haE, haF, mVecE, mVecF, Pi.single_apply, Ne.symm haE, Ne.symm haF]

theorem minusH_single [Invertible (2 : K)] {ν : K} (hν0 : ν ≠ 0) (i0 : Fin (n - 1))
    (j : Fin (2 * n)) :
    ∃ cc : K, (reflect (coordinateQuadMinus n K hn1 b c)
        (mVecE hn1 K i0 + (1 : K) • mVecF hn1 K i0) *
      reflect (coordinateQuadMinus n K hn1 b c) (mVecE hn1 K i0 + ν • mVecF hn1 K i0))
      (Pi.single j 1) = cc • Pi.single j 1 := by
  rw [minusH_apply hn1 K b c hν0 i0]
  by_cases hE : j = mE n hn1 i0
  · subst hE
    refine ⟨ν, ?_⟩
    funext a
    by_cases ha : a = mE n hn1 i0
    · subst ha
      simp [mVecE, mVecF, Pi.single_apply, mE_ne_mF hn1 i0 i0]
    · simp [mVecE, mVecF, Pi.single_apply, ha, mE_ne_mF hn1 i0 i0, Ne.symm ha]
  by_cases hF : j = mF n hn1 i0
  · subst hF
    refine ⟨ν⁻¹, ?_⟩
    funext a
    by_cases ha : a = mF n hn1 i0
    · subst ha
      simp [mVecE, mVecF, Pi.single_apply, mE_ne_mF hn1 i0 i0]
    · simp [mVecE, mVecF, Pi.single_apply, ha, mE_ne_mF hn1 i0 i0, Ne.symm ha]
  · refine ⟨1, ?_⟩
    funext a
    have e1 : (Pi.single j (1 : K) : Fin (2 * n) → K) (mE n hn1 i0) = 0 :=
      Pi.single_eq_of_ne (fun h => hE h.symm) _
    have e2 : (Pi.single j (1 : K) : Fin (2 * n) → K) (mF n hn1 i0) = 0 :=
      Pi.single_eq_of_ne (fun h => hF h.symm) _
    simp [e1, e2]

/-- Support of the tail reflection `s_t` (`t = e_{t0}`, `Q t = 1`). -/
theorem minusS_support (j i : Fin (2 * n))
    (h : (reflect (coordinateQuadMinus n K hn1 b c) (mVecT hn1 K)) (Pi.single j 1) i ≠ 0) :
    i = j ∨ (i = mT0 n hn1 ∧ (j = mT0 n hn1 ∨ j = mT1 n hn1)) := by
  rw [reflect_apply (by rw [minusQuad_mVecT]; exact one_ne_zero), minusQuad_mVecT,
    minusQuad_polar_T] at h
  by_contra hcon
  apply h
  have hcon' : i ≠ j ∧ (i = mT0 n hn1 → j ≠ mT0 n hn1 ∧ j ≠ mT1 n hn1) := by
    refine ⟨fun hij => hcon (Or.inl hij), fun hi0 => ⟨fun hj0 => hcon (Or.inr ⟨hi0, Or.inl hj0⟩),
      fun hj1 => hcon (Or.inr ⟨hi0, Or.inr hj1⟩)⟩⟩
  have hi : (Pi.single j (1 : K) : Fin (2 * n) → K) i = 0 := Pi.single_eq_of_ne hcon'.1 _
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_one]
  by_cases hi0 : i = mT0 n hn1
  · obtain ⟨hj0, hj1⟩ := hcon'.2 hi0
    have e0 : (Pi.single j (1 : K) : Fin (2 * n) → K) (mT0 n hn1) = 0 :=
      Pi.single_eq_of_ne (Ne.symm hj0) _
    have e1 : (Pi.single j (1 : K) : Fin (2 * n) → K) (mT1 n hn1) = 0 :=
      Pi.single_eq_of_ne (Ne.symm hj1) _
    rw [hi, e0, e1]
    simp
  · have : mVecT hn1 K i = 0 := Pi.single_eq_of_ne hi0 _
    rw [hi, this]
    simp

end

end NikolovSegal.Quasisimple.LargeField.AutForm
