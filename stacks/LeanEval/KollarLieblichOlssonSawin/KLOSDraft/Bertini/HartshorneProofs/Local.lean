module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Defs
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import StacksFrontier.AlgebraicGeometry.FormalGeometry.VarbaroConnectedness
import StacksFrontier.RingTheory.LocalCohomology.CohomologicalDimensionBounds

set_option maxSynthPendingDepth 3

/-!
# Hartshorne's local connectedness theorem (Grothendieck's connectedness theorem)

[Har62, Prop. 2.1], SGA 2 XIII 2.1: for a complete Noetherian local ring `(A, 𝔪)` all of whose
irreducible components have dimension `≥ e + 1`, and `f ∈ 𝔪` with `dim A/f = e`:
`c(A/f) ≥ min (c(A) - 1, e - 1)`.

This is derived from Varbaro's theorem (Stacks 0ECR, `StacksDraft`) together with
`cd(A, (f)) ≤ 1` (Stacks 0DX9).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order IsLocalRing PrimeSpectrum Stacks.Algebraization

universe u

namespace KLOS.Bertini.Hartshorne

private theorem krullDimToEInt_bot_lt (z : ℤ) : krullDimToEInt ⊥ < (z : EInt) := by
  show (⊥ : EInt) < _
  exact WithBot.bot_lt_coe _

/-- **Grothendieck–Hartshorne connectedness theorem (local form).**  `(A, 𝔪)` complete Noetherian
local, `f ∈ 𝔪` with `dim A/f = e`, every irreducible component of `Spec A` of dimension
`≥ min c e + 1` (this is the form needed without equidimensionality; for `c ≥ e` it is the usual
`≥ e + 1`).  If `Spec A` is connected in dimension `c`, then `Spec (A/f)` is connected in dimension
`min (c - 1) (e - 1)`. -/
theorem isConnectedInDim_quotient_span_singleton {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] (f : A) (hf : f ∈ maximalIdeal A)
    {c e : ℕ} (he : ringKrullDim (A ⧸ Ideal.span {f}) = e)
    (hcomp : ∀ P ∈ minimalPrimes A, ((min c e + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ P))
    (hc : IsConnectedInDim (Spec (.of A)) c) :
    IsConnectedInDim (Spec (.of (A ⧸ Ideal.span {f}))) (min (c - 1) (e - 1)) := by
  set I : Ideal A := Ideal.span {f} with hI
  have hIne : I ≠ ⊤ := fun h =>
    (IsLocalRing.mem_maximalIdeal _ |>.1 hf) (Ideal.span_singleton_eq_top.1 h)
  have hc' : c ≤ minDimDisconnectingClosed (PrimeSpectrum A) := by
    obtain ⟨⟨Z0, hZ0, hnc, hd⟩, -⟩ :=
      exists_isClosed_not_isConnected_compl_topologicalKrullDim_eq_minDim (A := A)
    by_contra h
    push Not at h
    apply hnc
    exact isConnected_iff_connectedSpace.2 (hc Z0 hZ0 (hd.trans_lt (by exact_mod_cast h)))
  have hd' : min c e + 1 ≤ minDimIrreducibleComponent (PrimeSpectrum A) := by
    obtain ⟨⟨C, hC, hCd⟩, -⟩ :=
      exists_irreducibleComponent_topologicalKrullDim_eq_minDim (A := A)
    rw [← PrimeSpectrum.zeroLocus_minimalPrimes] at hC
    obtain ⟨p, hp, rfl⟩ := hC
    have h1 := hcomp p hp
    simp only [Function.comp_apply] at hCd
    rw [← Stacks.Spectrum.LocalDimensionFormula.topologicalKrullDim_zeroLocus p, hCd] at h1
    exact_mod_cast h1
  have hcd : Stacks.LocalCohomology.cohomologicalDimension A I I.fg_of_isNoetherianRing ≤ 1 := by
    have := Stacks.LocalCohomology.cohomologicalDimension_le_card_generators A I
      I.fg_of_isNoetherianRing (n := 1) (fun _ => f) (by simp [hI])
    exact_mod_cast this
  intro T hT hTd
  let φ : PrimeSpectrum (A ⧸ I) → PrimeSpectrum A := comap (Ideal.Quotient.mk I)
  have hemb : Topology.IsClosedEmbedding φ :=
    isClosedEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective
  have hrange : Set.range φ = PrimeSpectrum.zeroLocus (I : Set A) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  have hZ : IsClosed (φ '' T) := hemb.isClosedMap T hT
  have hZY : φ '' T ⊆ PrimeSpectrum.zeroLocus (I : Set A) := fun x hx => by
    obtain ⟨y, -, rfl⟩ := hx
    exact hrange ▸ Set.mem_range_self y
  have hdimZ : topologicalKrullDim (φ '' T) = topologicalKrullDim T :=
    (IsHomeomorph.topologicalKrullDim_eq _ (hemb.toIsEmbedding.homeomorphImage T).isHomeomorph).symm
  have hmain := (isConnected_zeroLocus_diff_and_isConnected_puncturedSpectrum_quotient
    (A := A) I hIne).1 (φ '' T) hZ hZY (by
      rw [hdimZ]
      by_cases hbot : topologicalKrullDim T = ⊥
      · rw [hbot]; exact krullDimToEInt_bot_lt _
      · obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.1 hbot
        rw [← hy] at hTd
        have hy' : y < ((min (c - 1) (e - 1) : ℕ) : ℕ∞) := by exact_mod_cast hTd
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, y = n := by
          obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (fun h : y = ⊤ => by
            rw [h] at hy'
            exact absurd hy' (not_lt_of_ge le_top))
          exact ⟨n, hn.symm⟩
        have hn : n < min (c - 1) (e - 1) := by exact_mod_cast hy'
        rw [← hy]
        refine lt_of_eq_of_lt (krullDimToEInt_natCast n) ?_
        have h2 : ((n : ℤ) : EInt) < (((min (minDimDisconnectingClosed (PrimeSpectrum A) : ℤ)
            ((minDimIrreducibleComponent (PrimeSpectrum A) : ℤ) - 1) -
            Stacks.LocalCohomology.cohomologicalDimension A I I.fg_of_isNoetherianRing : ℤ)) : EInt) := by
          exact WithBotTop.coe_lt_coe.mpr (by omega : (n : ℤ) < min (minDimDisconnectingClosed (PrimeSpectrum A) : ℤ)
            ((minDimIrreducibleComponent (PrimeSpectrum A) : ℤ) - 1) -
            Stacks.LocalCohomology.cohomologicalDimension A I I.fg_of_isNoetherianRing)
        exact h2)
  have himg : PrimeSpectrum.zeroLocus (I : Set A) \ φ '' T = φ '' Tᶜ := by
    ext x
    constructor
    · rintro ⟨hx, hxT⟩
      obtain ⟨y, rfl⟩ := hrange ▸ hx
      exact ⟨y, fun hy => hxT ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hrange ▸ Set.mem_range_self y, fun ⟨z, hz, hzy⟩ => hy (hemb.injective hzy ▸ hz)⟩
  rw [himg] at hmain
  have : IsConnected Tᶜ :=
    ⟨(Set.image_nonempty).1 hmain.nonempty, (hemb.isInducing.isPreconnected_image).1 hmain.isPreconnected⟩
  exact isConnected_iff_connectedSpace.1 this

end KLOS.Bertini.Hartshorne

end
