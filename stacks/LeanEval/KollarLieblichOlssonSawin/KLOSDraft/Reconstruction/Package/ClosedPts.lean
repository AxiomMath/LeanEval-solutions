module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Assembly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ClosedPtsBertini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ClosedPts.Package
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective

set_option maxSynthPendingDepth 3

/-!
# The `closedPts` field of `KLOS.Package` (N4.2.4)

Uses `VeryAmpleModel.inSweep_of_isReducedMember` for the same `W = pkgW hmodel`, and
`KLOS.closedPts_of_data` with `V_m` = the image of the sections of `𝒪(D)^{⊗ m}` vanishing at the
reduced point `z` (Stacks 0FD5, `KLOS.theta`), `good` = geometrically reduced members; the
geometric inputs are `KLOS.exists_theta_nonvanishing` (0FD5 separation, proved) and
`KLOS.exists_open_reduced_theta` (Bertini on `X ∖ {z}`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {D : Div X}

theorem pkg_closedPts [CharZero κ] (hnorm : IsNormalScheme X) (hc : IsConstantField X κ) (hA : IsBasisAmple X D)
    (hdim : 2 ≤ topologicalKrullDim X)
    (hmodel : ∀ m : ℕ, 1 ≤ m → VeryAmpleModel S (m • D)) :
    ∀ z : X, IsClosed ({z} : Set X) → ∃ m₀, ∀ m ≥ m₀, ∃ s : Finset (L κ (m • D)),
      (∀ f ∈ s, InSweep κ (pkgW hmodel m) f) ∧
        (⋂ f ∈ s, (divisorOf (f : X.functionField) + m • D).supp) = {z} := by
  have : TopologicalSpace.NoetherianSpace X := by
    have := isNoetherian_of_isProjectiveHom S.isProjective
    infer_instance
  haveI := isNormal_of_isNormalScheme hnorm
  have hD : D.IsLocPrincipal := hA.isLocPrincipal
  haveI := OD_isInvertibleModule hD
  refine closedPts_of_data κ (pkgW hmodel)
    (fun m f => ∃ h : 1 ≤ m, (hmodel m h).toSheafModel.IsReducedMember f) ?_ ?_
  · rintro m f ⟨h, hf⟩
    rw [pkgW_of_pos hmodel h]
    exact (hmodel m h).inSweep_of_isReducedMember hnorm hdim hf
  · intro z hz
    obtain ⟨m₁, h₁⟩ := exists_theta_nonvanishing (hD := hD) (hmodel := hmodel) (z := z) (hz := hz)
    obtain ⟨m₂, h₂⟩ := exists_open_reduced_theta hD hmodel z hz hc hA hdim
    refine ⟨max (max m₁ m₂) 1, fun m hm => ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
    have hm₁ : m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
    have hm₂ : m₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
    set Mo := (hmodel m hm1).toSheafModel with hMo
    have hfin : FiniteDimensional κ (L κ (m • D)) := Module.Finite.of_basis (hmodel m hm1).b
    have hinj := theta_injective (hD := hD) (hmodel := hmodel) (z := z) (hz := hz) m hm1
    obtain ⟨O, hO, hOne, hOgood⟩ := h₂ m hm1 hm₂
    refine ⟨LinearMap.range (theta hD hmodel z hz m hm1), inferInstance, ?_, ?_, ?_, ?_, ?_⟩
    · rintro f ⟨v, rfl⟩ hf0
      rw [← Mo.support_eq _ hf0]
      exact TopologicalSpace.Closeds.isClosed (zeroScheme X Mo.M (Mo.e _)).support
    · rintro f ⟨v, rfl⟩ hf0
      exact (Mo.mem_vanishAt_iff_mem_supp z hf0).mp (theta_mem_vanishAt hD hmodel m hm1 v)
    · intro x hx
      obtain ⟨v, hv⟩ := h₁ m hm1 hm₁ x hx
      refine ⟨Mo.vanishAt x, fun hle => hv (hle ⟨v, rfl⟩), fun f hf hf0 hxf => ?_⟩
      exact (Mo.mem_vanishAt_iff_mem_supp x hf0).mpr hxf
    · let eq := LinearEquiv.ofInjective _ hinj
      refine ⟨eq '' O, IsZariskiOpen.image_linearEquiv eq hO, hOne.image _, ?_⟩
      rintro f ⟨v, hv, rfl⟩
      exact ⟨hm1, by simpa [eq] using hOgood v hv⟩
    · rintro f ⟨h, hf⟩
      exact hf.1

end KLOS

end
