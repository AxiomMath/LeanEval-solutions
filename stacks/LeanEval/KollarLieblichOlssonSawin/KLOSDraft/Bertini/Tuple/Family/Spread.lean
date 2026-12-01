module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.PolyBridge
public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.AffineApproximationFibre
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.UpperSemicontinuity
public import StacksFrontier.AlgebraicGeometry.Flatness.Compactification.NagataInputs
public import StacksFrontier.Topology.Constructible.NoetherianNeighbourhood
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian

set_option maxSynthPendingDepth 3

/-!
# Spreading out over `𝔸(ι; Spec k)`: dense good rational points contain a nonzero polynomial locus

For a proper family `φ : Z ⟶ 𝔸(ι; Spec k)` of finite presentation, the set of base points with
geometrically irreducible fibre of dimension `≤ d` is constructible. If it contains a Zariski dense
set of `k`-points it contains the nonvanishing locus of a nonzero polynomial.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Bertini.Tuple.Spread

open KLOS.Lsim.Avoid

variable {k : Type u} [Field k] {ι : Type u} [Finite ι]

theorem le_iff_lt_add_one {a : WithBot ℕ∞} {d : ℕ} :
    a ≤ (d : WithBot ℕ∞) ↔ a < ((d + 1 : ℕ) : WithBot ℕ∞) := by
  induction a using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      constructor
      · intro h
        exact absurd (WithBot.coe_le_coe.1 (by exact_mod_cast h)) (by simp [ENat.coe_ne_top])
      · intro h
        exact absurd (WithBot.coe_lt_coe.1 (by exact_mod_cast h)) (by simp)
    | coe a =>
      constructor
      · intro h
        have : a ≤ d := by exact_mod_cast h
        exact_mod_cast Nat.lt_succ_of_le this
      · intro h
        have : a < d + 1 := by exact_mod_cast h
        exact_mod_cast Nat.le_of_lt_succ this

instance : IrreducibleSpace (𝔸(ι; Spec (.of k))) :=
  (Scheme.homeoOfIso (AffineSpace.SpecIso ι (.of k))).irreducibleSpace_iff.mpr
    (inferInstanceAs (IrreducibleSpace (PrimeSpectrum (MvPolynomial ι k))))

instance : TopologicalSpace.NoetherianSpace (𝔸(ι; Spec (.of k))) :=
  (TopologicalSpace.noetherianSpace_iff_of_homeomorph (Scheme.homeoOfIso (AffineSpace.SpecIso ι (.of k)))).2
    inferInstance

theorem exists_poly_of_dense {Z : Scheme.{u}} (φ : Z ⟶ 𝔸(ι; Spec (.of k))) [IsProper φ]
    (hfp : FinitePresentation φ) (d : ℕ)
    (hdense : ∀ P : MvPolynomial ι k, P ≠ 0 → ∃ a : ι → k, MvPolynomial.eval a P ≠ 0 ∧
      ∀ p : Spec (.of k), GeometricallyIrreducible (φ.fiberToSpecResidueField (ratPoint a p)) ∧
        φ.fiberDimension (ratPoint a p) ≤ (d : WithBot ℕ∞)) :
    ∃ F : MvPolynomial ι k, F ≠ 0 ∧ ∀ a : ι → k, MvPolynomial.eval a F ≠ 0 →
      ∀ p : Spec (.of k), GeometricallyIrreducible (φ.fiberToSpecResidueField (ratPoint a p)) ∧
        φ.fiberDimension (ratPoint a p) ≤ (d : WithBot ℕ∞) := by
  classical
  haveI := hfp.1
  haveI : LocallyOfFiniteType φ := inferInstance
  haveI : UniversallyClosed φ := inferInstance
  have hloc := isLocallyConstructible_geometricallyIrreducible_fiber φ hfp
  have hc1 : Topology.IsConstructible
      {y : 𝔸(ι; Spec (.of k)) | GeometricallyIrreducible (φ.fiberToSpecResidueField y)} :=
    hloc.isConstructible_of_subset_of_isCompact (Set.subset_univ _) isCompact_univ
  have hopen : IsOpen {y : 𝔸(ι; Spec (.of k)) | φ.fiberDimension y < ((d + 1 : ℕ) : WithBot ℕ∞)} :=
    upperSemicontinuous_iff_isOpen_preimage.1 (upperSemicontinuous_fiberDimension φ) _
  have hc2 := Stacks.Compactification.isConstructible_of_isOpen_of_isCompact hopen (TopologicalSpace.NoetherianSpace.isCompact _)
  set good := {y : 𝔸(ι; Spec (.of k)) | GeometricallyIrreducible (φ.fiberToSpecResidueField y)} ∩
    {y | φ.fiberDimension y < ((d + 1 : ℕ) : WithBot ℕ∞)} with hgood
  have hc : Topology.IsConstructible good := hc1.inter hc2
  have hdens : Dense good := by
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨P, hP0, hP⟩ := exists_poly_of_isOpen ⟨U, hU⟩ hne
    obtain ⟨a, ha, hga⟩ := hdense P hP0
    obtain ⟨p⟩ : Nonempty (Spec (.of k)) := ⟨⟨⊥, inferInstance⟩⟩
    exact ⟨ratPoint a p, hP a ha p, (hga p).1, le_iff_lt_add_one.1 (hga p).2⟩
  obtain ⟨U0, hU0, hne0, hsub⟩ := hc.exists_isOpen_nonempty_subset_of_dense hdens
  obtain ⟨F, hF0, hF⟩ := exists_poly_of_isOpen ⟨U0, hU0⟩ hne0
  refine ⟨F, hF0, fun a ha p => ?_⟩
  have := hsub (hF a ha p)
  exact ⟨this.1, le_iff_lt_add_one.2 this.2⟩

end KLOS.Bertini.Tuple.Spread

end
