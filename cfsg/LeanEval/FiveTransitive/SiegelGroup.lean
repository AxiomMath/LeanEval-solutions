module

public import LeanEval.FiveTransitive.SiegelAlg
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.NoncommRing
public import Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Siegel

open QuadraticMap Matrix
open scoped commutatorElement

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (Q : QuadraticForm K (ι → K))

/-- Matrix of `nl`. -/
@[expose] noncomputable def Nmat (u v : ι → K) : Matrix ι ι K := LinearMap.toMatrix' (nl Q u v)

theorem Nmat_mulVec (u v x : ι → K) : Nmat Q u v *ᵥ x = nl Q u v x := by
  simp [Nmat, ← Matrix.toLin'_apply]

variable {Q}

theorem Matrix.eq_of_mulVec_eq {A B : Matrix ι ι K} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := by
  apply Matrix.toLin'.injective
  exact LinearMap.ext h

theorem Nmat_mul_self {u v : ι → K} (h : Sing Q u v) : Nmat Q u v * Nmat Q u v = 0 := by
  apply Matrix.eq_of_mulVec_eq
  intro x
  rw [← Matrix.mulVec_mulVec, Nmat_mulVec, Nmat_mulVec, h.nl_nl]; simp

/-- The Siegel transformation `T_{u,v} = 1 + N_{u,v}` as an element of `GL`. -/
@[expose] noncomputable def Tgl {u v : ι → K} (h : Sing Q u v) : GL ι K where
  val := 1 + Nmat Q u v
  inv := 1 - Nmat Q u v
  val_inv := by
    have := Nmat_mul_self h
    calc (1 + Nmat Q u v) * (1 - Nmat Q u v) = 1 - Nmat Q u v * Nmat Q u v := by noncomm_ring
      _ = 1 := by rw [this, sub_zero]
  inv_val := by
    have := Nmat_mul_self h
    calc (1 - Nmat Q u v) * (1 + Nmat Q u v) = 1 - Nmat Q u v * Nmat Q u v := by noncomm_ring
      _ = 1 := by rw [this, sub_zero]

theorem Tgl_val {u v : ι → K} (h : Sing Q u v) : (Tgl h).val = 1 + Nmat Q u v := rfl

theorem Tgl_mulVec {u v : ι → K} (h : Sing Q u v) (x : ι → K) :
    (Tgl h).val *ᵥ x = x + nl Q u v x := by
  rw [Tgl_val, Matrix.add_mulVec, Matrix.one_mulVec, Nmat_mulVec]

theorem Tgl_inv_mulVec {u v : ι → K} (h : Sing Q u v) (x : ι → K) :
    (Tgl h)⁻¹.val *ᵥ x = x - nl Q u v x := by
  show (1 - Nmat Q u v) *ᵥ x = _
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Nmat_mulVec]

variable (Q)

/-- The group of isometries as a subgroup of `GL`. -/
@[expose] def isoSub : Subgroup (GL ι K) where
  carrier := {A | ∀ v, Q (A.val *ᵥ v) = Q v}
  one_mem' := fun v => by simp
  mul_mem' := fun {A B} hA hB v => by
    show Q ((A * B).val *ᵥ v) = Q v
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hA, hB]
  inv_mem' := fun {A} hA v => by
    show Q ((A⁻¹).val *ᵥ v) = Q v
    have := hA ((A⁻¹).val *ᵥ v)
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at this
    exact this.symm

variable {Q}

theorem Tgl_mem_isoSub {u v : ι → K} (h : Sing Q u v) : Tgl h ∈ isoSub Q := fun x => by
  rw [Tgl_mulVec]; exact h.q_add_nl x

/-- The linear map of an isometry. -/
@[expose] noncomputable def eA (A : GL ι K) : (ι → K) →ₗ[K] (ι → K) := Matrix.toLin' A.val

theorem eA_apply (A : GL ι K) (x : ι → K) : eA A x = A.val *ᵥ x := by
  simp [eA, Matrix.toLin'_apply]

theorem Sing.map {u v : ι → K} (h : Sing Q u v) {A : GL ι K} (hA : A ∈ isoSub Q) :
    Sing Q (A.val *ᵥ u) (A.val *ᵥ v) := by
  have he : ∀ x, Q (eA A x) = Q x := fun x => by rw [eA_apply]; exact hA x
  refine ⟨?_, ?_, ?_⟩
  · rw [← eA_apply, he]; exact h.qu
  · rw [← eA_apply, he]; exact h.qv
  · rw [← eA_apply, ← eA_apply, polar_map_eq Q (eA A) he]; exact h.uv

theorem conj_Tgl {u v : ι → K} (h : Sing Q u v) {A : GL ι K} (hA : A ∈ isoSub Q) :
    A * Tgl h * A⁻¹ = Tgl (h.map hA) := by
  have he : ∀ x, Q (eA A x) = Q x := fun x => by rw [eA_apply]; exact hA x
  apply Units.ext
  apply Matrix.eq_of_mulVec_eq
  intro x
  rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Tgl_mulVec,
    Tgl_mulVec]
  set y := (A⁻¹).val *ᵥ x with hy
  have hAy : A.val *ᵥ y = x := by
    rw [hy, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have := nl_map Q (eA A) he u v y
  rw [eA_apply, eA_apply, eA_apply, eA_apply] at this
  rw [Matrix.mulVec_add, hAy, ← hAy, this]

/-- Steinberg commutator relation in `GL`. -/
theorem comm_Tgl {a b c d : ι → K} (h1 : Sing Q a c) (h2 : Sing Q d b) (hab : Sing Q a b)
    (had : polar Q a d = 0) (hbc : polar Q b c = 0) (hcd : polar Q c d = 1) :
    ⁅Tgl h1, Tgl h2⁆ = Tgl hab := by
  apply Units.ext
  apply Matrix.eq_of_mulVec_eq
  intro x
  rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Tgl_inv_mulVec, Tgl_inv_mulVec, Tgl_mulVec,
    Tgl_mulVec]
  have := steinberg a b c d h1.qu hab.qv h1.qv h2.qu hab.uv h1.uv had hbc h2.vu hcd x
  rw [Tgl_mulVec]
  exact this

end CFSG.Applications.LeanEval.FiveTransitive.Siegel
