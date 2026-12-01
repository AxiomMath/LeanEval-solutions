module

public import StacksFrontier.RingTheory.KrullDimension.FiniteTypeOverField

set_option maxSynthPendingDepth 3

/-!
# Algebraicity from dimension

If `B` is a finitely generated domain over a field `k` with `ringKrullDim B ≤ 1` and `ψ ∈ B` is
transcendental over `k`, then `B` is algebraic over `k[X]` (with `X ↦ ψ`). We also record that
algebraicity descends along a surjection of coefficient rings. This is used in the Hilbertian
fibre argument for the pencil charts in the Lift step of the KLOS linkage chain.

## Main results
* `KLOS.Link.Lift.HP.isAlgebraic_of_surj` : an element algebraic over a quotient ring is algebraic
  over the ring.
* `KLOS.Link.Lift.HP.isAlgebraic_of_dim` : a one-dimensional finite-type `k`-domain containing a
  transcendental `ψ` is algebraic over `k[X]`.
-/

@[expose] public noncomputable section
namespace KLOS.Link.Lift.HP
open Polynomial

theorem isAlgebraic_of_surj {R S E : Type*} [CommRing R] [CommRing S] [CommRing E] [Algebra R E]
    [Algebra S E] (f : R →+* S) (hf : Function.Surjective f)
    (hc : ∀ r, algebraMap R E r = algebraMap S E (f r)) {e : E} (h : IsAlgebraic S e) :
    IsAlgebraic R e := by
  obtain ⟨Q, hQ0, hQ⟩ := h
  obtain ⟨Q', rfl⟩ := Polynomial.map_surjective f hf Q
  refine ⟨Q', fun h0 => hQ0 (by simp [h0]), ?_⟩
  have hcomp : algebraMap R E = (algebraMap S E).comp f := RingHom.ext hc
  rw [aeval_def, hcomp, ← eval₂_map]
  exact hQ

theorem isAlgebraic_of_dim {k B : Type*} [Field k] [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] [Algebra k[X] B] [IsScalarTower k k[X] B]
    (hψ : Transcendental k (algebraMap k[X] B X)) (hdim : ringKrullDim B ≤ 1) :
    Algebra.IsAlgebraic k[X] B := by
  classical
  set E := FractionRing B
  have h1 := (Stacks.KrullDimension.TranscendenceDegree.solution.{_, _, _, 0} k B E).1
  have h2 : Algebra.trdeg k E ≤ 1 := by
    rw [h1] at hdim
    have : Cardinal.toENat (Algebra.trdeg k E) ≤ 1 := by exact_mod_cast hdim
    exact Cardinal.toENat_le_one.mp this
  set ψE : E := algebraMap B E (algebraMap k[X] B X) with hψE
  have hx : AlgebraicIndependent k (fun _ : Unit => ψE) :=
    algebraicIndependent_unique_type_iff.mpr
      ((transcendental_algebraMap_iff (IsFractionRing.injective B E)).mpr hψ)
  have hb : IsTranscendenceBasis k (fun _ : Unit => ψE) :=
    hx.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa using h2)
  haveI := hb.isAlgebraic
  set S₁ := Algebra.adjoin k (Set.range (fun _ : Unit => ψE)) with hS₁
  have hmem : ψE ∈ S₁ := Algebra.subset_adjoin ⟨(), rfl⟩
  let f : k[X] →+* S₁ := (aeval (⟨ψE, hmem⟩ : S₁) : k[X] →ₐ[k] S₁)
  have hfval : ∀ p : k[X], (f p : E) = aeval ψE p := fun p => by
    simp [f, ← aeval_algHom_apply]
  have hsurj : Function.Surjective f := by
    rintro ⟨e, he⟩
    have hs : e ∈ Algebra.adjoin k {ψE} := by
      rwa [hS₁, Set.range_const] at he
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hs
    obtain ⟨p, hp⟩ := hs
    exact ⟨p, Subtype.ext (by rw [hfval]; exact hp)⟩
  have hc : ∀ p : k[X], algebraMap k[X] E p = algebraMap S₁ E (f p) := by
    intro p
    show _ = (f p : E)
    rw [hfval]
    have : IsScalarTower.toAlgHom k k[X] E = aeval ψE := by
      apply Polynomial.algHom_ext
      simp [hψE, IsScalarTower.algebraMap_apply k[X] B E]
    exact congrArg (fun φ => φ p) this
  refine ⟨fun b => ?_⟩
  have h3 : IsAlgebraic S₁ (algebraMap B E b) := Algebra.IsAlgebraic.isAlgebraic _
  have h4 := isAlgebraic_of_surj f hsurj hc h3
  exact (isAlgebraic_algebraMap_iff (IsFractionRing.injective B E)).mp h4

end KLOS.Link.Lift.HP
end
