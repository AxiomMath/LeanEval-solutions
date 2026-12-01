module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.KummerDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Kummer.Division.Assemble
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Kummer.Division.Zmul

set_option maxSynthPendingDepth 3

/-!
# Node KR-S2: the division schemes `{w ∈ J | w^ℓ = γ}` are finite étale (dictionary)

For an abelian scheme `J → Spec A` over `A = k[X]_f` (`char k = 0`, so `ℓ` is invertible on `A`), the
multiplication `[ℓ] : J → J` is finite étale (StacksDraft `GroupScheme/Torsion.lean`:
`ZPowFiniteLocallyFree`, `ZPowEtaleInvertible`), and for `γ ∈ J(A)` the base change
`W_γ = J ×_{[ℓ], J, γ} Spec A` is a finite étale `A`-scheme (affine since finite), `Spec C_γ`, of rank
`ℓ^{2g} > 0` (for `γ = 1` this is `J[ℓ]`, `torsion J ℓ`, `torsionPointsEquiv`,
`etale_torsion_hom`, `isFiniteLocallyFreeOfRank_torsion_hom`).
`DivisionModel` records only what the assembly `exists_kummerRing` needs: the functor of points
`B ↦ {w ∈ J(B) | w^ℓ = γ_B}` is represented by `C_γ`, naturally in the `A`-algebra `B`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Polynomial

universe u

namespace KLOS.Neron.Spec

variable {A : Type u} [CommRing A]

/-- A finite étale `A`-algebra `C` representing `B ↦ {w ∈ J(B) | w^ℓ = γ}` (naturally in `B`). -/
structure DivisionModel (J : Over (Spec (CommRingCat.of A))) [GrpObj J] (ℓ : ℕ)
    (γ : Sections J) where
  C : Type u
  [commRing : CommRing C]
  [algebra : Algebra A C]
  [finite : Module.Finite A C]
  [etale : Algebra.Etale A C]
  rank_pos : 0 < Module.finrank A C
  pts : ∀ (B : Type u) [CommRing B] [Algebra A B], (C →ₐ[A] B) ≃
    {w : PtsAt J (algebraMap A B) // w ^ ℓ = PtsAt.ofSection J (algebraMap A B) γ}
  natural : ∀ (B B' : Type u) [CommRing B] [Algebra A B] [CommRing B'] [Algebra A B']
    (ρ : B →ₐ[A] B') (φ : C →ₐ[A] B),
    (pts B' (ρ.comp φ)).1 = PtsAt.map J ρ.toRingHom ρ.comp_algebraMap (pts B φ).1

attribute [instance] DivisionModel.commRing DivisionModel.algebra DivisionModel.finite
  DivisionModel.etale

/-- (KR-S2) **The division schemes are finite étale**: for `ℓ > 0` (invertible, `char k = 0`), an
abelian scheme `J` over `Spec k[X]_f` and `γ ∈ J(A)`, `{w | w^ℓ = γ}` is represented by a finite étale
`A`-algebra of positive rank. -/
theorem exists_divisionModel {k : Type u} [Field k] [CharZero k] (f : k[X]) (hf : f ≠ 0)
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J] [IsCommMonObj J]
    [IsAbelianScheme J] (ℓ : ℕ) (hℓ : 0 < ℓ) (γ : Sections J) : Nonempty (DivisionModel J ℓ γ) := by
  haveI : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  haveI : IsNoetherianRing (Localization.Away f) :=
    IsLocalization.isNoetherianRing (Submonoid.powers f) _ inferInstance
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of (Localization.Away f))) := by
    haveI : IsNoetherianRing (CommRingCat.of (Localization.Away f)) :=
      inferInstanceAs (IsNoetherianRing (Localization.Away f))
    infer_instance
  have hu : IsUnit ((ℓ : ℤ) : Γ(Spec (CommRingCat.of (Localization.Away f)), ⊤)) := by
    have h0 : IsUnit ((ℓ : ℤ) : Localization.Away f) := by
      have : ((ℓ : ℤ) : Localization.Away f) = algebraMap k (Localization.Away f) (ℓ : k) := by
        simp
      rw [this]
      exact (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hℓ.ne')).map _
    have := h0.map (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).commRingCatIsoToRingEquiv.symm
    simpa using this
  obtain ⟨hE, hS, hF⟩ := Division.zmul_finite_etale_surjective J ℓ hu
  haveI := hE
  haveI := hS
  haveI := hF
  obtain ⟨m⟩ := Division.exists_model J ℓ γ
  exact ⟨{ C := m.C, rank_pos := m.rank_pos, pts := m.pts, natural := m.natural }⟩

end KLOS.Neron.Spec

end
