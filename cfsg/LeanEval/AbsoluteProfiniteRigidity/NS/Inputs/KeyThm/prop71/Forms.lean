module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.prop71.Schur
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Perfect

/-! # Invariant alternating forms on a simple module -/

public section

namespace NikolovSegal.KeyThm.Prop71

universe u v w

section Forms

variable {F : Type*} [Field F] {M : Type v} [AddCommGroup M] [Module F M]

theorem alt_skew (B : LinearMap.BilinForm F M) (h : ∀ a, B a a = 0) (a b : M) :
    B a b = - B b a := by
  have := h (a + b)
  simp only [map_add, LinearMap.add_apply, h a, h b] at this
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; simpa using this)

variable {G : Type u} [Group G] [DistribMulAction G M]

theorem nondeg_of_simple (hs : GSimple G M) (B : LinearMap.BilinForm F M)
    (hinv : ∀ (g : G) (a b : M), B (g • a) (g • b) = B a b) (halt : ∀ a, B a a = 0)
    (hne : ∃ a b, B a b ≠ 0) : B.Nondegenerate := by
  have hl : ∀ x, (∀ y, B x y = 0) → x = 0 := by
    let S : AddSubgroup M :=
      { carrier := {a | ∀ b, B a b = 0}
        zero_mem' := fun b => by simp
        add_mem' := fun {a a'} ha ha' b => by simp [ha b, ha' b]
        neg_mem' := fun {a} ha b => by simp [ha b] }
    rcases hs S (fun g a ha b => by
      have := hinv g a (g⁻¹ • b)
      rw [smul_inv_smul] at this
      show B (g • a) b = 0
      rw [this]; exact ha _) with h | h
    · intro x hx
      have : x ∈ S := hx
      rw [h] at this
      simpa using this
    · exfalso
      obtain ⟨a, b, hab⟩ := hne
      have : a ∈ S := by rw [h]; trivial
      exact hab (this b)
  refine ⟨?_, ?_⟩
  · exact hl
  · intro y hy
    apply hl
    intro x
    rw [alt_skew B halt, hy x, neg_zero]

end Forms

end NikolovSegal.KeyThm.Prop71

namespace NikolovSegal.KeyThm.Prop71

universe u v

section Classification

variable {F : Type*} [Field F] {M : Type v} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
  {G : Type u} [Group G] [DistribMulAction G M]

/-- Every invariant alternating form is `B (t ·) ·` for a `B`-self-adjoint `G`-endomorphism `t`. -/
theorem exists_selfadj (B B' : LinearMap.BilinForm F M) (hB : B.Nondegenerate)
    (hBinv : ∀ (g : G) (a b : M), B (g • a) (g • b) = B a b)
    (hBalt : ∀ a, B a a = 0)
    (hB'inv : ∀ (g : G) (a b : M), B' (g • a) (g • b) = B' a b)
    (hB'alt : ∀ a, B' a a = 0) :
    ∃ t : M →ₗ[F] M, (∀ (g : G) (a : M), t (g • a) = g • t a) ∧
      (∀ a b, B (t a) b = B' a b) ∧ (∀ a b, B (t a) b = B a (t b)) := by
  let D := B.toDual hB
  let t : M →ₗ[F] M := D.symm.toLinearMap ∘ₗ B'
  have ht : ∀ a b, B (t a) b = B' a b := by
    intro a b
    have : D (t a) = B' a := D.apply_symm_apply (B' a)
    have h2 := congrArg (fun φ => φ b) this
    simpa [D, LinearMap.BilinForm.toDual_def] using h2
  refine ⟨t, ?_, ht, ?_⟩
  · intro g a
    have h : ∀ b, B (t (g • a) - g • t a) b = 0 := by
      intro b
      have e1 : B (g • t a) b = B' (g • a) b := by
        have := hBinv g (t a) (g⁻¹ • b)
        rw [smul_inv_smul] at this
        rw [this, ht]
        have := hB'inv g a (g⁻¹ • b)
        rw [smul_inv_smul] at this
        exact this.symm
      rw [map_sub, LinearMap.sub_apply, ht, e1, sub_self]
    exact sub_eq_zero.mp (hB.1 _ h)
  · intro a b
    rw [ht, alt_skew B' hB'alt, ← ht, alt_skew B hBalt]
    simp

end Classification

end NikolovSegal.KeyThm.Prop71
