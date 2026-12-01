module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.FibreMultOneAlg
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

set_option maxSynthPendingDepth 3

/-!
# The local lemma in terms of a DVR inside the function field
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe u

namespace KLOS.Lift6410.FM1

theorem exists_mem_unif {k K R : Type u} [Field k] [Field K] [Algebra k K] [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] (e : R →+* K) (he : Function.Injective e)
    (ϖ : R) (hϖ : Irreducible ϖ) (A B : Subalgebra k K) [Algebra A B]
    (hcomp : ∀ a : A, ((algebraMap A B a : B) : K) = (a : K))
    (Q : Ideal B) [Q.IsPrime]
    (hloc : ∀ x : K, x ∈ e.range ↔ ∃ b c : B, c ∉ Q ∧ x * (c : K) = b)
    (hp0 : Q.comap (algebraMap A B) ≠ ⊥)
    (hred : IsReduced (B ⊗[A] (Q.comap (algebraMap A B)).ResidueField)) :
    ∃ a : A, a ∈ Q.comap (algebraMap A B) ∧ ∃ u : Rˣ, e u * e ϖ = (a : K) := by
  have h1 : (1 : B) ∉ Q := fun h => Ideal.IsPrime.ne_top ‹Q.IsPrime›
    ((Ideal.eq_top_iff_one _).mpr h)
  have hrange : ∀ b : B, (b : K) ∈ e.range := fun b =>
    (hloc b).mpr ⟨b, 1, h1, by simp⟩
  let β0 : B →+* e.range := (B.val.toRingHom).codRestrict e.range hrange
  let ε : R ≃+* e.range := RingEquiv.ofBijective e.rangeRestrict
    ⟨fun a b h => he (congrArg Subtype.val h), e.rangeRestrict_surjective⟩
  let β : B →+* R := ε.symm.toRingHom.comp β0
  have hβ : ∀ b : B, e (β b) = (b : K) := by
    intro b
    have := ε.apply_symm_apply (β0 b)
    have h2 := congrArg (fun z : e.range => (z : K)) this
    exact h2
  have hinj : Function.Injective β := fun b1 b2 h =>
    Subtype.val_injective ((hβ b1).symm.trans ((congrArg e h).trans (hβ b2)))
  have hfrac : ∀ r : R, ∃ b c : B, c ∉ Q ∧ β b = r * β c := by
    intro r
    obtain ⟨b, c, hc, hbc⟩ := (hloc (e r)).mp ⟨r, rfl⟩
    refine ⟨b, c, hc, he ?_⟩
    rw [hβ, map_mul, hβ]
    exact hbc.symm
  have hunit : ∀ b ∉ Q, IsUnit (β b) := by
    intro b hb
    have hb0 : (b : K) ≠ 0 := fun h => hb (by
      have : b = 0 := Subtype.val_injective (by simpa using h)
      rw [this]; exact Ideal.zero_mem _)
    obtain ⟨r, hr⟩ := (hloc (b : K)⁻¹).mpr ⟨1, b, hb, by simp [hb0]⟩
    refine IsUnit.of_mul_eq_one r (he ?_)
    rw [map_mul, hβ, hr, map_one]
    exact mul_inv_cancel₀ hb0
  have hnu : ∀ b ∈ Q, ¬ IsUnit (β b) := by
    intro b hb ⟨v, hv⟩
    obtain ⟨b', c', hc', hbc'⟩ := hfrac (↑v⁻¹ : R)
    apply hc'
    have : b * b' = c' := by
      apply hinj
      rw [map_mul, hbc', ← hv]
      calc (v : R) * (↑v⁻¹ * β c') = (↑v * ↑v⁻¹) * β c' := by ring
        _ = β c' := by simp
    rw [← this]
    exact Ideal.mul_mem_right _ _ hb
  have hAB : Function.Injective (algebraMap A B) := fun a1 a2 h =>
    Subtype.val_injective (by
      have := congrArg (fun z : B => (z : K)) h
      simpa [hcomp] using this)
  obtain ⟨a, ha, u, hu⟩ := exists_mem_valuation_one ϖ hϖ hAB β hinj Q hunit hnu hfrac hp0 hred
  refine ⟨a, ha, u, ?_⟩
  have := congrArg e hu
  rw [hβ, hcomp, map_mul] at this
  exact this.symm

end KLOS.Lift6410.FM1

end
