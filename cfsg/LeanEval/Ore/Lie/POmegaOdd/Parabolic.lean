module

public import LeanEval.Ore.Lie.POmegaOdd.Lev
public import LeanEval.Ore.Lie.POmegaOdd.Zgrp
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Unipotent radicals `Q⁺ = Q(E)` and `Q⁻ = Q(F)` of the maximal parabolics `Stab(E)`, `Stab(F)`

`Qs false` fixes `E` pointwise, acts trivially on `V/E^⊥` (the `F`-coordinates are unchanged), is an isometry of
determinant `1`.  `Qs true` is the same with the roles of `E` and `F` exchanged.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- the isotropic basis vectors of the side `b` (`false`: `e_j`, `true`: `f_j`). -/
@[expose] def sd (n : ℕ) (b : Bool) (j : Fin n) : Ix n := if b then .inr (.inl j) else .inl j
/-- the opposite side. -/
@[expose] def osd (n : ℕ) (b : Bool) (j : Fin n) : Ix n := sd n (!b) j

/-- `g` fixes the basis vectors of side `b`. -/
@[expose] def fixCols (n : ℕ) (K : Type) [Field K] (b : Bool) : Subgroup (GL (Ix n) K) where
  carrier := {g | ∀ j, act g (Pi.single (sd n b j) 1) = Pi.single (sd n b j) 1}
  one_mem' := fun j => act_one _
  mul_mem' := by
    intro g h hg hh j
    rw [act_mul, hh j, hg j]
  inv_mem' := by
    intro g hg j
    have := congrArg (act g⁻¹) (hg j)
    rw [act_inv_act] at this
    exact this.symm

/-- `g` leaves the coordinates of the opposite side `osd b` unchanged. -/
@[expose] def fixRows (n : ℕ) (K : Type) [Field K] (b : Bool) : Subgroup (GL (Ix n) K) where
  carrier := {g | ∀ v i, act g v (osd n b i) = v (osd n b i)}
  one_mem' := fun v i => by rw [act_one]
  mul_mem' := by
    intro g h hg hh v i
    rw [act_mul, hg, hh]
  inv_mem' := by
    intro g hg v i
    have := hg (act g⁻¹ v) i
    rw [act_act_inv] at this
    exact this.symm

theorem sd_ne_osd (b : Bool) (j k : Fin n) : sd n b j ≠ osd n b k := by
  cases b <;> simp [sd, osd]

theorem ix_cases (b : Bool) (a : Ix n) : a = .inr (.inr ()) ∨ (∃ k, a = sd n b k) ∨ ∃ k, a = osd n b k := by
  rcases a with i | i | ⟨⟩ <;> cases b <;> simp [sd, osd]

theorem sd_ne_z (b : Bool) (k : Fin n) : sd n b k ≠ .inr (.inr ()) := by cases b <;> simp [sd]
theorem osd_ne_z (b : Bool) (k : Fin n) : osd n b k ≠ .inr (.inr ()) := by cases b <;> simp [osd, sd]

theorem entry_sd_zero {g : GL (Ix n) K} {b : Bool} (hg : g ∈ fixCols n K b) (a : Ix n) (k : Fin n)
    (hne : a ≠ sd n b k) : (g : Matrix (Ix n) (Ix n) K) a (sd n b k) = 0 := by
  have := congrFun (hg k) a
  rw [← entry_eq_act n g a (sd n b k)] at this
  simpa [Pi.single_apply, hne] using this

theorem entry_osd_zero {g : GL (Ix n) K} {b : Bool} (hg : g ∈ fixRows n K b) (a : Ix n) (k : Fin n)
    (hne : a ≠ osd n b k) : (g : Matrix (Ix n) (Ix n) K) (osd n b k) a = 0 := by
  have := hg (Pi.single a 1) k
  rw [← entry_eq_act n g (osd n b k) a] at this
  simpa [Pi.single_apply, Ne.symm hne] using this

/-- Unipotent radical of the stabiliser of the maximal isotropic subspace of side `b`
(`false`: `Q⁺ = Q(E)`, `true`: `Q⁻ = Q(F)`): isometries fixing the side-`b` vectors, leaving the opposite
coordinates unchanged and with `(z,z)`-entry `1`. -/
@[expose] def Qs (n : ℕ) (K : Type) [Field K] (b : Bool) : Subgroup (GL (Ix n) K) where
  carrier := {g | g ∈ IsoGrp (StatedQuadOdd n K) ∧ g ∈ fixCols n K b ∧ g ∈ fixRows n K b ∧
    (g : Matrix (Ix n) (Ix n) K) (.inr (.inr ())) (.inr (.inr ())) = 1}
  one_mem' := ⟨Subgroup.one_mem _, Subgroup.one_mem _, Subgroup.one_mem _, by simp⟩
  mul_mem' := by
    rintro g h ⟨hgI, hgc, hgr, hgz⟩ ⟨hhI, hhc, hhr, hhz⟩
    refine ⟨Subgroup.mul_mem _ hgI hhI, Subgroup.mul_mem _ hgc hhc, Subgroup.mul_mem _ hgr hhr, ?_⟩
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (.inr (.inr ()))]
    · rw [hgz, hhz]; simp
    · intro a _ ha
      rcases ix_cases b a with h | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact absurd h ha
      · rw [entry_sd_zero hgc _ k (Ne.symm (sd_ne_z b k)), zero_mul]
      · rw [entry_osd_zero hhr _ k (Ne.symm (osd_ne_z b k)), mul_zero]
    · simp
  inv_mem' := by
    rintro g ⟨hgI, hgc, hgr, hgz⟩
    have hI := Subgroup.inv_mem _ hgI
    have hc := Subgroup.inv_mem _ hgc
    have hr := Subgroup.inv_mem _ hgr
    refine ⟨hI, hc, hr, ?_⟩
    have h1 := congrFun (congrFun (congrArg (fun m : GL (Ix n) K => (m : Matrix (Ix n) (Ix n) K))
      (mul_inv_cancel g)) (.inr (.inr ()))) (.inr (.inr ()))
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (.inr (.inr ()))] at h1
    · rw [hgz, one_mul] at h1
      simpa using h1
    · intro a _ ha
      rcases ix_cases b a with h | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact absurd h ha
      · rw [entry_sd_zero hgc _ k (Ne.symm (sd_ne_z b k)), zero_mul]
      · rw [entry_osd_zero hr _ k (Ne.symm (osd_ne_z b k)), mul_zero]
    · simp

end CFSG.LeanEval.Ore
