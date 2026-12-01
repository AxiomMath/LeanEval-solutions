module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDTrace

set_option maxSynthPendingDepth 3

/-!
# Proof of the transport step of `ntd_decomposition`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k]

/-- An embedding `ι : k₁ → Ω` into an algebraically closed field extends along `ι₀ : k₁ → kbar`
when `kbar/k` is algebraic. -/
theorem exists_extend_embedding (k₁ kbar Ω : Type u) [Field k₁] [Field kbar] [Field Ω]
    [Algebra k k₁] [Algebra k kbar] [Algebra k Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic k kbar]
    (ι₀ : k₁ →ₐ[k] kbar) (ι : k₁ →ₐ[k] Ω) :
    ∃ κ : kbar →ₐ[k] Ω, κ.comp ι₀ = ι := by
  letI : Algebra k₁ kbar := ι₀.toRingHom.toAlgebra
  letI : Algebra k₁ Ω := ι.toRingHom.toAlgebra
  haveI : IsScalarTower k k₁ kbar := IsScalarTower.of_algebraMap_eq fun x => (ι₀.commutes x).symm
  haveI : IsScalarTower k k₁ Ω := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  haveI : Algebra.IsAlgebraic k₁ kbar := Algebra.IsAlgebraic.tower_top (K := k) k₁
  let κ : kbar →ₐ[k₁] Ω := IsAlgClosed.lift
  refine ⟨κ.restrictScalars k, ?_⟩
  ext x
  exact κ.commutes x

theorem ntd_decomposition_aux (h : k[X])
    (J'' : Over (Spec (CommRingCat.of (Localization.Away h)))) [GrpObj J''] [IsCommMonObj J'']
    [IsAbelianScheme J'']
    (Tr : TraceData h J'')
    (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosed kbar] [Algebra.IsAlgebraic k kbar]
    (ι₀ : Tr.k₁ →ₐ[k] kbar)
    (G' : Finset (Sec h J'' Tr.k₁))
    (hdec : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (ι : kbar →ₐ[k] Ω)
        (s : Sec h J'' Ω),
        ∃ (x : PtsAt Tr.B (ι.comp ι₀).toRingHom) (g' : Sec h J'' Tr.k₁),
          g' ∈ Subgroup.closure (G' : Set (Sec h J'' Tr.k₁)) ∧
          s = Tr.τSec Ω (ι.comp ι₀).toRingHom (ι.comp ι₀).comp_algebraMap x *
            SecMap h J'' (ι.comp ι₀) g') :
    ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (ι : Tr.k₁ →ₐ[k] Ω) (s : Sec h J'' Ω),
      ∃ (x : PtsAt Tr.B ι.toRingHom) (g' : Sec h J'' Tr.k₁),
        s = Tr.τSec Ω ι.toRingHom ι.comp_algebraMap x * SecMap h J'' ι g' := by
  intro Ω _ _ _ ι s
  obtain ⟨κ, hκ⟩ := exists_extend_embedding Tr.k₁ kbar Ω ι₀ ι
  obtain ⟨x, g', -, hs⟩ := hdec Ω κ s
  have key : ∀ ι' : Tr.k₁ →ₐ[k] Ω, κ.comp ι₀ = ι' →
      ∀ (x : PtsAt Tr.B (κ.comp ι₀).toRingHom),
      s = Tr.τSec Ω (κ.comp ι₀).toRingHom (κ.comp ι₀).comp_algebraMap x *
            SecMap h J'' (κ.comp ι₀) g' →
      ∃ (x : PtsAt Tr.B ι'.toRingHom) (g' : Sec h J'' Tr.k₁),
        s = Tr.τSec Ω ι'.toRingHom ι'.comp_algebraMap x * SecMap h J'' ι' g' := by
    intro ι' e
    subst e
    intro x hs
    exact ⟨x, g', hs⟩
  exact key ι hκ x hs

end KLOS.Descent

end
