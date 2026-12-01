module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.AutForm.OrthDefs
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.AutForm.OrthCosets

/-!
# Coordinates for the plus-type quadratic form

Index bookkeeping (`pE`, `pF`) and basic identities for the quadratic form
`coordinateQuadPlus`, used for the automorphism form of `PΩ^+` (Nikolov–Segal, Annals 2007, §6).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open CFSG.ClassicalGroups.Orthogonal

noncomputable section

variable (n : ℕ) (K : Type) [Field K]

@[expose] def pE (i : Fin n) : Fin (2 * n) := plusIndexEquiv n (.inl i)
@[expose] def pF (i : Fin n) : Fin (2 * n) := plusIndexEquiv n (.inr i)

theorem pE_injective : Function.Injective (pE n) := fun i j h => by
  have := (plusIndexEquiv n).injective h
  simpa using this

theorem pF_injective : Function.Injective (pF n) := fun i j h => by
  have := (plusIndexEquiv n).injective h
  simpa using this

theorem pE_ne_pF (i j : Fin n) : pE n i ≠ pF n j := fun h => by
  have := (plusIndexEquiv n).injective h
  simp at this

theorem plusQuad_apply (v : Fin (2 * n) → K) :
    coordinateQuadPlus n K v = ∑ i : Fin n, v (pE n i) * v (pF n i) :=
  coordinateQuadPlus_apply n K v

theorem plusQuad_polar (x y : Fin (2 * n) → K) :
    QuadraticMap.polar (coordinateQuadPlus n K) x y =
      ∑ i : Fin n, (x (pE n i) * y (pF n i) + x (pF n i) * y (pE n i)) := by
  unfold QuadraticMap.polar
  rw [plusQuad_apply, plusQuad_apply, plusQuad_apply]
  simp only [Pi.add_apply]
  have h : ∀ i : Fin n, (x (pE n i) + y (pE n i)) * (x (pF n i) + y (pF n i)) -
      x (pE n i) * x (pF n i) - y (pE n i) * y (pF n i) =
      x (pE n i) * y (pF n i) + x (pF n i) * y (pE n i) := fun i => by ring
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => h i

@[expose] def pVecE (i : Fin n) : Fin (2 * n) → K := Pi.single (pE n i) 1
@[expose] def pVecF (i : Fin n) : Fin (2 * n) → K := Pi.single (pF n i) 1

@[simp] theorem pVecE_pE (i j : Fin n) : pVecE n K i (pE n j) = if j = i then 1 else 0 := by
  simp [pVecE, Pi.single_apply, (pE_injective n).eq_iff]

@[simp] theorem pVecE_pF (i j : Fin n) : pVecE n K i (pF n j) = 0 := by
  simp [pVecE, Pi.single_apply, (pE_ne_pF n i j).symm]

@[simp] theorem pVecF_pF (i j : Fin n) : pVecF n K i (pF n j) = if j = i then 1 else 0 := by
  simp [pVecF, Pi.single_apply, (pF_injective n).eq_iff]

@[simp] theorem pVecF_pE (i j : Fin n) : pVecF n K i (pE n j) = 0 := by
  simp [pVecF, Pi.single_apply, pE_ne_pF n j i]

theorem plusQuad_pVecE (i : Fin n) : coordinateQuadPlus n K (pVecE n K i) = 0 := by
  rw [plusQuad_apply]
  exact Finset.sum_eq_zero fun j _ => by simp

theorem plusQuad_pVecF (i : Fin n) : coordinateQuadPlus n K (pVecF n K i) = 0 := by
  rw [plusQuad_apply]
  exact Finset.sum_eq_zero fun j _ => by simp

/-- The hyperbolic pair `(e_i, f_i)` of the plus model. -/
@[expose] def plusPair (i : Fin n) : HypPair (coordinateQuadPlus n K) where
  e := pVecE n K i
  f := pVecF n K i
  Q_e := plusQuad_pVecE n K i
  Q_f := plusQuad_pVecF n K i
  polar_ef := by
    rw [plusQuad_polar]
    simp

theorem plusPair_orth {i j : Fin n} (h : i ≠ j) : (plusPair n K i).Orth (plusPair n K j) where
  ee := by
    rw [plusQuad_polar]
    simp [plusPair]
  ef := by
    rw [plusQuad_polar]
    simp [plusPair]
    intro k
    exact h k.symm
  fe := by
    rw [plusQuad_polar]
    simp [plusPair]
    intro k
    exact h k.symm
  ff := by
    rw [plusQuad_polar]
    simp [plusPair]


variable {n K}

theorem plusQuad_polar_v (i : Fin n) (c : K) (y : Fin (2 * n) → K) :
    QuadraticMap.polar (coordinateQuadPlus n K) (pVecE n K i + c • pVecF n K i) y =
      y (pF n i) + c * y (pE n i) := by
  rw [plusQuad_polar]
  have : ∀ j : Fin n, ((pVecE n K i + c • pVecF n K i) (pE n j) * y (pF n j) +
      (pVecE n K i + c • pVecF n K i) (pF n j) * y (pE n j)) =
      if j = i then y (pF n j) + c * y (pE n j) else 0 := by
    intro j
    by_cases h : j = i <;> simp [h]
  rw [Finset.sum_congr rfl fun j _ => this j]
  simp

theorem plusQuad_vec_add_smul (i : Fin n) (c : K) :
    coordinateQuadPlus n K (pVecE n K i + c • pVecF n K i) = c := by
  rw [plusQuad_apply]
  have : ∀ j : Fin n, (pVecE n K i + c • pVecF n K i) (pE n j) *
      (pVecE n K i + c • pVecF n K i) (pF n j) = if j = i then c else 0 := by
    intro j
    by_cases h : j = i <;> simp [h]
  rw [Finset.sum_congr rfl fun j _ => this j]
  simp

theorem plusH_apply [Invertible (2 : K)] {ν : K} (hν0 : ν ≠ 0) (i : Fin n)
    (x : Fin (2 * n) → K) :
    (reflect (coordinateQuadPlus n K) (pVecE n K i + (1 : K) • pVecF n K i) *
      reflect (coordinateQuadPlus n K) (pVecE n K i + ν • pVecF n K i)) x =
    x + ((ν - 1) * x (pE n i)) • pVecE n K i + ((ν⁻¹ - 1) * x (pF n i)) • pVecF n K i := by
  have h1 : coordinateQuadPlus n K (pVecE n K i + (1 : K) • pVecF n K i) = 1 :=
    plusQuad_vec_add_smul i 1
  have hν : coordinateQuadPlus n K (pVecE n K i + ν • pVecF n K i) = ν :=
    plusQuad_vec_add_smul i ν
  have hs₁ : ∀ y, reflect (coordinateQuadPlus n K) (pVecE n K i + (1 : K) • pVecF n K i) y =
      y - (QuadraticMap.polar (coordinateQuadPlus n K) (pVecE n K i + (1 : K) • pVecF n K i) y /
        coordinateQuadPlus n K (pVecE n K i + (1 : K) • pVecF n K i)) •
        (pVecE n K i + (1 : K) • pVecF n K i) :=
    reflect_apply (by rw [h1]; exact one_ne_zero)
  have hsν : ∀ y, reflect (coordinateQuadPlus n K) (pVecE n K i + ν • pVecF n K i) y =
      y - (QuadraticMap.polar (coordinateQuadPlus n K) (pVecE n K i + ν • pVecF n K i) y /
        coordinateQuadPlus n K (pVecE n K i + ν • pVecF n K i)) •
        (pVecE n K i + ν • pVecF n K i) :=
    reflect_apply (by rw [hν]; exact hν0)
  rw [LinearEquiv.mul_apply, hs₁, hsν, h1, hν, plusQuad_polar_v, plusQuad_polar_v]
  funext a
  by_cases haE : a = pE n i
  · subst haE
    simp
    field_simp
    ring
  by_cases haF : a = pF n i
  · subst haF
    simp
    field_simp
    ring
  · simp [haE, haF, pVecE, pVecF, Pi.single_apply, Ne.symm haE, Ne.symm haF]

theorem plusH_diag [Invertible (2 : K)] {ν : K} (hν0 : ν ≠ 0) (i0 : Fin n) (j i : Fin (2 * n))
    (hij : i ≠ j) :
    (reflect (coordinateQuadPlus n K) (pVecE n K i0 + (1 : K) • pVecF n K i0) *
      reflect (coordinateQuadPlus n K) (pVecE n K i0 + ν • pVecF n K i0))
      (Pi.single j 1) i = 0 := by
  rw [plusH_apply hν0 i0]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h0 : (Pi.single j (1 : K) : Fin (2 * n) → K) i = 0 := Pi.single_eq_of_ne hij _
  have h1 : pVecE n K i0 i * (Pi.single j (1 : K) : Fin (2 * n) → K) (pE n i0) = 0 := by
    by_cases h : i = pE n i0
    · subst h
      have : pE n i0 ≠ j := hij
      simp [Pi.single_apply, this]
    · simp [pVecE, Pi.single_apply, h]
  have h2 : pVecF n K i0 i * (Pi.single j (1 : K) : Fin (2 * n) → K) (pF n i0) = 0 := by
    by_cases h : i = pF n i0
    · subst h
      have : pF n i0 ≠ j := hij
      simp [Pi.single_apply, this]
    · simp [pVecF, Pi.single_apply, h]
  rw [h0]
  linear_combination (ν - 1) * h1 + (ν⁻¹ - 1) * h2

/-- The reflection in `e_i + f_i` swaps the two coordinates (up to sign). -/
theorem plusS_entry (i0 : Fin n) (j a : Fin (2 * n))
    (ha : a ≠ Equiv.swap (pE n i0) (pF n i0) j) :
    (reflect (coordinateQuadPlus n K) (pVecE n K i0 + (1 : K) • pVecF n K i0))
      (Pi.single j 1) a = 0 := by
  have h1 : coordinateQuadPlus n K (pVecE n K i0 + (1 : K) • pVecF n K i0) = 1 :=
    plusQuad_vec_add_smul i0 1
  rw [reflect_apply (by rw [h1]; exact one_ne_zero), h1, plusQuad_polar_v]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_one, one_mul]
  by_cases hjE : j = pE n i0
  · subst hjE
    simp only [Equiv.swap_apply_left] at ha
    simp [pVecE, pVecF, Pi.single_apply, ha, (pE_ne_pF n i0 i0)]
  by_cases hjF : j = pF n i0
  · subst hjF
    simp only [Equiv.swap_apply_right] at ha
    simp [pVecE, pVecF, Pi.single_apply, ha, (pE_ne_pF n i0 i0).symm]
  · rw [Equiv.swap_apply_of_ne_of_ne hjE hjF] at ha
    have e1 : (Pi.single j (1 : K) : Fin (2 * n) → K) (pF n i0) = 0 :=
      Pi.single_eq_of_ne (fun h => hjF h.symm) _
    have e2 : (Pi.single j (1 : K) : Fin (2 * n) → K) (pE n i0) = 0 :=
      Pi.single_eq_of_ne (fun h => hjE h.symm) _
    rw [e1, e2]
    simp [Pi.single_eq_of_ne ha]

theorem plusH_single [Invertible (2 : K)] {ν : K} (hν0 : ν ≠ 0) (i0 : Fin n) (j : Fin (2 * n)) :
    ∃ c : K, (reflect (coordinateQuadPlus n K) (pVecE n K i0 + (1 : K) • pVecF n K i0) *
      reflect (coordinateQuadPlus n K) (pVecE n K i0 + ν • pVecF n K i0))
      (Pi.single j 1) = c • Pi.single j 1 := by
  rw [plusH_apply hν0 i0]
  by_cases hE : j = pE n i0
  · subst hE
    refine ⟨ν, ?_⟩
    funext a
    by_cases ha : a = pE n i0
    · subst ha
      simp [pVecE, pVecF, Pi.single_apply, pE_ne_pF n i0 i0]
    · simp [pVecE, pVecF, Pi.single_apply, ha, pE_ne_pF n i0 i0, Ne.symm ha]
  by_cases hF : j = pF n i0
  · subst hF
    refine ⟨ν⁻¹, ?_⟩
    funext a
    by_cases ha : a = pF n i0
    · subst ha
      simp [pVecE, pVecF, Pi.single_apply, pE_ne_pF n i0 i0]
    · simp [pVecE, pVecF, Pi.single_apply, ha, pE_ne_pF n i0 i0, Ne.symm ha]
  · refine ⟨1, ?_⟩
    funext a
    have e1 : (Pi.single j (1 : K) : Fin (2 * n) → K) (pE n i0) = 0 :=
      Pi.single_eq_of_ne (fun h => hE h.symm) _
    have e2 : (Pi.single j (1 : K) : Fin (2 * n) → K) (pF n i0) = 0 :=
      Pi.single_eq_of_ne (fun h => hF h.symm) _
    simp [e1, e2]

end

end NikolovSegal.Quasisimple.LargeField.AutForm
