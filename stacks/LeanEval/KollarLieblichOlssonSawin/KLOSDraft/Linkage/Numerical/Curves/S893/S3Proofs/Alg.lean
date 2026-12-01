module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S3Proofs.Fibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S3Proofs.SplitGen

set_option maxSynthPendingDepth 3

/-!
# S3, algebraic part: simultaneous splitting for finitely many finite étale domains
-/

@[expose] public noncomputable section

universe u

namespace KLOS.S893.S3

open KLOS

/-- Algebraic core of S3: finitely many finite étale faithful domain extensions `Bᵢ` of `A` are
simultaneously split over a maximal ideal avoiding `f`.  Proof: embed all `Bᵢ` into
`Ω = \bar{Frac A}`, let `B'` be the `A`-subalgebra generated; it is a finite domain, split over a
suitable `m` by `exists_maximal_split_gen`, and the splitting descends to each `Bᵢ`
(`residue_surj_of_hom`, `split_of_residue_surj`). -/
theorem exists_family_split {k A : Type u} [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] {ι : Type u} [Finite ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, IsDomain (B i)] [∀ i, Algebra A (B i)]
    [∀ i, Module.Finite A (B i)] [∀ i, Algebra.Etale A (B i)] [∀ i, FaithfulSMul A (B i)]
    (hA : ¬ Algebra.IsAlgebraic k A) (f : A) (hf : f ≠ 0) :
    ∃ m : Ideal A, m.IsMaximal ∧ f ∉ m ∧ ∀ i, ∃ n, IsSplitAlg (algebraMap A (B i)) m n := by
  classical
  let Ω := AlgebraicClosure (FractionRing A)
  have hinjΩ : Function.Injective (algebraMap A Ω) :=
    (algebraMap (FractionRing A) Ω).injective.comp (IsFractionRing.injective A (FractionRing A))
  haveI : FaithfulSMul A Ω := (faithfulSMul_iff_algebraMap_injective A Ω).2 hinjΩ
  haveI : ∀ i, Algebra.IsAlgebraic A (B i) := fun i => inferInstance
  let ψ : ∀ i, B i →ₐ[A] Ω := fun i => IsAlgClosed.lift
  have hψ : ∀ i, Function.Injective (ψ i) := by
    intro i
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hbot : RingHom.ker (ψ i : B i →+* Ω) = ⊥ := by
      apply Ideal.eq_bot_of_comap_eq_bot (R := A)
      ext a
      simp only [Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot]
      show (ψ i : B i →+* Ω) (algebraMap A (B i) a) = 0 ↔ a = 0
      rw [show (ψ i : B i →+* Ω) (algebraMap A (B i) a) = algebraMap A Ω a from (ψ i).commutes a]
      exact ⟨fun h => hinjΩ (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩
    have : x ∈ RingHom.ker (ψ i : B i →+* Ω) := hx
    rw [hbot] at this
    exact this
  have hgen : ∀ i, ∃ t : Finset (B i), Submodule.span A (t : Set (B i)) = ⊤ := fun i =>
    Module.Finite.fg_top (R := A) (M := B i)
  choose t ht using hgen
  let S : Set Ω := ⋃ i, (ψ i) '' (t i : Set (B i))
  have hSfin : S.Finite := Set.finite_iUnion fun i => ((t i).finite_toSet.image _)
  let B' : Subalgebra A Ω := Algebra.adjoin A S
  have hrange : ∀ i x, ψ i x ∈ B' := by
    intro i x
    have hle : (⊤ : Submodule A (B i)) ≤ Submodule.comap (ψ i).toLinearMap B'.toSubmodule := by
      rw [← ht i, Submodule.span_le]
      intro y hy
      exact Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨i, Set.mem_image_of_mem _ hy⟩)
    exact hle (Submodule.mem_top (x := x))
  haveI : Algebra.IsIntegral A B' := Algebra.IsIntegral.adjoin (by
    rintro x hx
    obtain ⟨i, y, -, rfl⟩ := Set.mem_iUnion.1 hx
    exact (Algebra.IsIntegral.isIntegral y).map (ψ i))
  haveI : Algebra.FiniteType A B' :=
    (Subalgebra.fg_iff_finiteType B').1 ⟨hSfin.toFinset, by simp [B']⟩
  haveI : Module.Finite A B' := Algebra.IsIntegral.finite
  haveI : FaithfulSMul A B' := (faithfulSMul_iff_algebraMap_injective A B').2 (by
    intro a b hab
    apply hinjΩ
    have := congrArg (fun z : B' => (z : Ω)) hab
    simpa using this)
  let φ : ∀ i, B i →ₐ[A] B' := fun i => (ψ i).codRestrict B' (hrange i)
  have hφ : ∀ i, Function.Injective (φ i) := by
    intro i x y hxy
    apply hψ i
    have := congrArg (fun z : B' => (z : Ω)) hxy
    simpa [φ] using this
  obtain ⟨m, hm, hfm, n, hn⟩ := exists_maximal_split_gen (B := B') hA f hf
  refine ⟨m, hm, hfm, fun i => ?_⟩
  exact split_of_residue_surj (B := B i) m
    (fun Q hQ hmQ => residue_surj_of_hom (φ i) (hφ i) m n hn Q hmQ)

end KLOS.S893.S3

end
