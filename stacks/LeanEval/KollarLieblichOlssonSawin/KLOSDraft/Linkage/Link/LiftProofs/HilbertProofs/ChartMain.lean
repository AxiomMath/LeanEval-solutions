module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.HilbertProofs.ChartRatio
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.HilbertProofs.ChartAffine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.Basic

set_option maxSynthPendingDepth 3

/-!
# Pencil charts on curves

Let `X` be a proper (NPVar) `k`-scheme with ample invertible sheaf `M`, `C` a closed irreducible
subset of dimension `≤ 1`, and `s, t` global sections whose zero loci do not meet on `C`. We build
a one-dimensional finite-type `k`-domain `B` with an element `ψ` such that for every `a : k` the
zero locus of `s + a t` on `C` is the image of the primes containing `ψ + a`. This combines
`ChartRatio` (the ratio `s/t`) and `ChartAffine`.

## Main results
* `KLOS.Link.Lift.HP.exists_pencil_chart_aux` : existence of the pencil chart `(B, ψ, π)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift.HP

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

attribute [local instance] Stacks.SectionsVanishingOnSubscheme.isInvertible_of_isInvertibleModule

theorem exists_pencil_chart_aux (h : NPVar X k f) (M : X.Modules) [IsInvertibleModule X M]
    (hM : IsAmple X M) (C : Set X) (hC : IsClosed C ∧ IsIrreducible C)
    (hCdim : topologicalKrullDim C ≤ 1)
    (s t : Stacks.Bertini.globalSections k f M)
    (hbpf : ∀ x ∈ C, x ∈ Stacks.Ample.nonvanishingLocus M (secA s) ∨
      x ∈ Stacks.Ample.nonvanishingLocus M (secA t))
    (hs : ∃ x ∈ C, x ∈ Stacks.Ample.nonvanishingLocus M (secA s))
    (hz : ∃ x ∈ C, x ∉ Stacks.Ample.nonvanishingLocus M (secA s)) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B) (_ : Algebra.FiniteType k B)
      (ψ : B) (π : PrimeSpectrum B → X),
      ψ ≠ 0 ∧ ¬ IsUnit ψ ∧ ringKrullDim B ≤ 1 ∧
      ∀ a : k, π '' {p | ψ + algebraMap k B a ∈ p.asIdeal} =
        C ∩ (Stacks.Ample.nonvanishingLocus M (secA (s + a • t)))ᶜ := by
  haveI := h.isProper
  haveI : LocallyOfFiniteType f := inferInstance
  have hUaff : IsAffineOpen (Stacks.NonvanishingOpen.nonvanishingOpen X M (secA t)) :=
    Stacks.AmpleNonvanishingUniversallyClosed.isAffineOpen_nonvanishingOpen_of_isAmple
      M hM (Stacks.SectionRingProjMorphism.ToSpecZero.universallyClosed_toSpecΓ f) (secA t)
  set U := Stacks.NonvanishingOpen.nonvanishingOpen X M (secA t) with hUdef
  have hUc : (U : Set X) = Stacks.Ample.nonvanishingLocus M (secA t) :=
    Stacks.NonvanishingOpen.coe_nonvanishingOpen X M (secA t)
  haveI : IsIntegral (redSub C) := LP.redSub_isIntegral hC
  have hrange : Set.range (redSubι C) = C := LP.range_redSubι hC.1
  obtain ⟨x₀, hx₀C, hx₀s⟩ := hz
  have hx₀U : x₀ ∈ U := by
    rw [← SetLike.mem_coe, hUc]
    exact (hbpf x₀ hx₀C).resolve_left hx₀s
  obtain ⟨B, _, _, _, _, φ, π, hal, hdim, hP⟩ := chart_affine f (redSubι C) U hUaff
    ⟨x₀, hx₀U, by rw [hrange]; exact hx₀C⟩
  obtain ⟨ψ, hψ⟩ := ratio_chart M (secA s) (secA t)
  rw [hrange] at hdim hP
  have key : ∀ a : k, π '' {p | φ ψ + algebraMap k B a ∈ p.asIdeal} =
      C ∩ (Stacks.Ample.nonvanishingLocus M (secA (s + a • t)))ᶜ := by
    intro a
    obtain ⟨r, hr⟩ : ∃ r : Γ(X, ⊤), r = Stacks.Bertini.baseRingHom k f a := ⟨_, rfl⟩
    have hsm : secA (s + a • t) = secA s + r • secA t := by rw [hr]; rfl
    have h1 : φ ψ + algebraMap k B a = φ (ψ + X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r) := by
      rw [map_add, hal, hr]
    ext x
    rw [h1, hP]
    constructor
    · rintro ⟨hxC, hxU, hxb⟩
      refine ⟨hxC, fun hx => hxb ?_⟩
      rw [hsm] at hx
      exact (hψ _ x hxU).1 hx
    · rintro ⟨hxC, hx⟩
      by_cases hxU : x ∈ U
      · refine ⟨hxC, hxU, fun hb => hx ?_⟩
        rw [hsm]
        exact (hψ _ x hxU).2 hb
      · exfalso
        have hxt : x ∉ Stacks.Ample.nonvanishingLocus M (secA t) := by
          rwa [← hUc]
        have hxs := (hbpf x hxC).resolve_right hxt
        apply hx
        have h3 : secA s = secA (s + a • t) + (-(r • secA t)) := by rw [hsm]; abel
        rw [h3] at hxs
        rcases Stacks.Ample.nonvanishingLocus_add_subset M _ _ hxs with h4 | h4
        · exact h4
        · exfalso
          rw [Stacks.Ample.nonvanishingLocus_neg] at h4
          exact hxt (Stacks.Ample.nonvanishingLocus_smul_subset M r _ h4)
  have hbo : ∀ x ∈ U, x ∈ Stacks.Ample.nonvanishingLocus M (secA s) ↔ x ∈ X.basicOpen ψ := by
    intro x hx
    have := hψ 0 x hx
    simpa using this
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, φ ψ, π, ?_, ?_, ?_, key⟩
  · intro h0
    obtain ⟨x₁, hx₁C, hx₁s⟩ := hs
    have hx₁t : True := trivial
    have hirr := hC.2.2
    have hso : IsOpen (Stacks.Ample.nonvanishingLocus M (secA s)) := by
      rw [← Stacks.NonvanishingOpen.coe_nonvanishingOpen X M (secA s)]
      exact (Stacks.NonvanishingOpen.nonvanishingOpen X M (secA s)).isOpen
    obtain ⟨x₂, hx₂C, hx₂s, hx₂U⟩ := hirr _ _ hso
      U.isOpen ⟨x₁, hx₁C, hx₁s⟩ ⟨x₀, hx₀C, hx₀U⟩
    have h1 := (hP 0 x₂).2 ⟨hx₂C, hx₂U, by simp⟩
    rw [map_zero, ← h0] at h1
    have h2 := (hP ψ x₂).1 h1
    exact h2.2.2 ((hbo x₂ hx₂U).1 hx₂s)
  · intro hu
    have : x₀ ∈ π '' {p | φ ψ ∈ p.asIdeal} :=
      (hP ψ x₀).2 ⟨hx₀C, hx₀U, fun hb => hx₀s ((hbo x₀ hx₀U).2 hb)⟩
    obtain ⟨p, hp, -⟩ := this
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hp hu)
  · exact hdim.trans hCdim

end KLOS.Link.Lift.HP
end
