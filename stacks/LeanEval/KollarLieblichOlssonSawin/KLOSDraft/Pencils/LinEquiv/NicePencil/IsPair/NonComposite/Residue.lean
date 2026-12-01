module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Local
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.NonComposite.ResidueSep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.NonComposite.ResidueLocal

set_option maxSynthPendingDepth 3

/-!
# `k` is algebraically closed in the residue field of a geometrically integral prime divisor

If `Y` is a prime divisor with `IsGeomIntegralDiv f Y` (the integral closed subscheme `Y` is
geometrically integral over `k`, char `0`), then any element of the residue field
`κ(Y) = 𝒪_{X,Y}/𝔪_Y` that is algebraic over `k` lies in `k`.

Proof: `GeometricallyIrreducible` of `Y` gives `separableClosure k κ(Y) = ⊥`
(`AlgebraicGeometry.geometricallyIrreducible_tfae_functionField`, Stacks 054Q; compare
`FreshPair.separableClosure_residue_down`), and in characteristic `0` algebraic = separable.
Here the statement is phrased inside `K(X)`: `z ∈ 𝒪_{X,Y}` and the residue class `z̄` satisfies a
nonzero polynomial over `k` ⇒ `z ≡ c` for a constant `c ∈ k`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil.IsPairProof

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X]

theorem residue_const_of_geomIntegral [CharZero k] {Y : CodimOne X} (hY : IsGeomIntegralDiv f Y) :
    letI := functionFieldAlgebra f
    ∀ z : X.functionField, z ∈ FibresB.locRing Y.1 → ∀ p : Polynomial k, p ≠ 0 →
      (Polynomial.aeval z p = 0 ∨ 0 < X.ord (Polynomial.aeval z p) Y.1) →
      ∃ c : k, (z - algebraMap k X.functionField c = 0 ∨
        0 < X.ord (z - algebraMap k X.functionField c) Y.1) := by
  intro z hz p hp hzp
  letI := functionFieldAlgebra f
  have hy : coheight Y.1 = 1 := Y.2
  obtain ⟨a, rfl⟩ := hz
  letI := stalkAlg f Y.1
  letI := FreshPair.resAlg f Y.1
  let φ : X.presheaf.stalk Y.1 →ₐ[k] X.functionField :=
    { algebraMap (X.presheaf.stalk Y.1) X.functionField with
      commutes' := fun c => (stalk_compat_fn f Y.1 c).symm }
  let ψ : X.presheaf.stalk Y.1 →ₐ[k] X.residueField Y.1 :=
    { (X.residue Y.1).hom with commutes' := fun c => stalk_compat_res f Y.1 c }
  have hφinj : Function.Injective φ := fun x y h => IsFractionRing.injective (X.presheaf.stalk Y.1) X.functionField h
  have hφa : φ a = algebraMap (X.presheaf.stalk Y.1) X.functionField a := rfl
  have hmem : Polynomial.aeval a p ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk Y.1) := by
    by_cases h0 : Polynomial.aeval a p = 0
    · rw [h0]; exact zero_mem _
    · have e : Polynomial.aeval (φ a) p = φ (Polynomial.aeval a p) :=
        (Polynomial.aeval_algHom_apply φ a p)
      have hzp' : Polynomial.aeval (φ a) p = 0 ∨ 0 < X.ord (Polynomial.aeval (φ a) p) Y.1 := hzp
      rw [e] at hzp'
      rcases hzp' with h | h
      · exact absurd (hφinj (h.trans (map_zero φ).symm)) h0
      · exact (ord_pos_iff_mem_maximalIdeal hy h0).1 h
  have halg : IsAlgebraic k (ψ a) := by
    refine ⟨p, hp, ?_⟩
    rw [Polynomial.aeval_algHom_apply ψ a p]
    exact (IsLocalRing.residue_eq_zero_iff _).2 hmem
  have hsep : IsSeparable k (ψ a) := PerfectField.separable_of_irreducible (minpoly.irreducible halg.isIntegral)
  have hbot := separableClosure_residue_of_geomIntegral hY
  have hin : ψ a ∈ separableClosure k (X.residueField Y.1) := mem_separableClosure_iff.2 hsep
  rw [hbot] at hin
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 hin
  refine ⟨c, ?_⟩
  have hc' : a - algebraMap k (X.presheaf.stalk Y.1) c ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk Y.1) := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    have : ψ (a - algebraMap k (X.presheaf.stalk Y.1) c) = 0 := by
      rw [map_sub, AlgHom.commutes, ← hc, sub_self]
    exact this
  have e2 : φ (a - algebraMap k (X.presheaf.stalk Y.1) c) =
      φ a - algebraMap k X.functionField c := by
    rw [map_sub, AlgHom.commutes]
  by_cases h0 : a - algebraMap k (X.presheaf.stalk Y.1) c = 0
  · left
    have h2 : φ a - algebraMap k X.functionField c = 0 := by rw [← e2, h0, map_zero]
    exact h2
  · right
    have h1 : 0 < X.ord (φ (a - algebraMap k (X.presheaf.stalk Y.1) c)) Y.1 :=
      (ord_pos_iff_mem_maximalIdeal hy h0).2 hc'
    rw [e2] at h1
    exact h1

end KLOS.NicePencil.IsPairProof

end
