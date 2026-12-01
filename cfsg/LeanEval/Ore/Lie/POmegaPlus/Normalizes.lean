module

public import CFSG.Open.StatedDefs

/-!
# POmegaPlus: the isometry group normalises `Ω`

Membership in the isometry group `⟨O(Q)⟩` is exactly preserving `Q` (`mem_isoGrp_iff`), `Ω ≤ O(Q)` (`statedOmega_le_isoGrp`), and conjugation by the isometry group normalises `Ω` (`conj_mem_statedOmega`).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open

/-- The full isometry group `⟨O(Q)⟩` as used in the matrix model. -/
@[expose] def isoGrp {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (Q : (ι → K) → K) : Subgroup (GL ι K) :=
  Subgroup.closure {A : GL ι K | ∀ v : ι → K, Q (Matrix.mulVec (A : Matrix ι ι K) v) = Q v}

/-- Membership in the isometry group is exactly preserving `Q`. -/
theorem mem_isoGrp_iff {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (Q : (ι → K) → K) (A : GL ι K) :
    A ∈ isoGrp Q ↔ ∀ v : ι → K, Q (Matrix.mulVec (A : Matrix ι ι K) v) = Q v := by
  constructor
  · intro hA
    induction hA using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => intro v; simp
    | mul x y _ _ hx hy =>
      intro v
      rw [Units.val_mul, ← Matrix.mulVec_mulVec, hx, hy]
    | inv x _ hx =>
      intro v
      have := hx (Matrix.mulVec ((x⁻¹ : GL ι K) : Matrix ι ι K) v)
      rw [Matrix.mulVec_mulVec] at this
      simpa using this.symm
  · intro h
    exact Subgroup.subset_closure h

theorem statedOmega_eq {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (Q : (ι → K) → K) : StatedOmega Q = ⁅isoGrp Q, isoGrp Q⁆ := rfl

theorem statedOmega_le_isoGrp {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (Q : (ι → K) → K) : StatedOmega Q ≤ isoGrp Q := by
  rw [statedOmega_eq, Subgroup.commutator_def, Subgroup.closure_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact (isoGrp Q).mul_mem ((isoGrp Q).mul_mem ((isoGrp Q).mul_mem ha hb) ((isoGrp Q).inv_mem ha))
    ((isoGrp Q).inv_mem hb)

/-- Conjugation by the isometry group normalises `Ω`. -/
theorem conj_mem_statedOmega {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (Q : (ι → K) → K) {c : GL ι K} (hc : c ∈ isoGrp Q) {x : GL ι K} (hx : x ∈ StatedOmega Q) :
    c * x * c⁻¹ ∈ StatedOmega Q := by
  rw [statedOmega_eq] at hx ⊢
  have h1 : (isoGrp Q).map (MulAut.conj c).toMonoidHom = isoGrp Q := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      simpa using (isoGrp Q).mul_mem ((isoGrp Q).mul_mem hc hy) ((isoGrp Q).inv_mem hc)
    · intro y hy
      refine ⟨c⁻¹ * y * c, ?_, by simp [mul_assoc]⟩
      exact (isoGrp Q).mul_mem ((isoGrp Q).mul_mem ((isoGrp Q).inv_mem hc) hy) hc
  have h2 := Subgroup.map_commutator (isoGrp Q) (isoGrp Q) (MulAut.conj c).toMonoidHom
  rw [h1] at h2
  rw [← h2]
  exact ⟨x, hx, by simp⟩

end CFSG.LeanEval.Ore
