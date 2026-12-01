module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.Incidence
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.PolyBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus

set_option maxSynthPendingDepth 3

/-!
# From a good rational tuple to genericity

If some tuple `s ∈ ∏ Γ(Mᵢ, ⊤)` has `Z ∩ ⋂ Z(sᵢ) = ∅`, then the set of such tuples is `IsGeneric`
(it contains the nonvanishing locus of a nonzero polynomial in the coordinates).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace KLOS.Lsim.Avoid

open KLOS.Bertini

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {r : ℕ}
  (M : Fin r → X.Modules) [∀ i, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M i)]

variable [IsIntegral X] [IsLocallyNoetherian X] in
/-- The two definitions of the zero set of a global section agree. -/
theorem zeroLocus_eq_zeroSetOf' (N : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] (s : Γ(N, ⊤)) :
    KLOS.Bertini.zeroLocus N s = zeroSetOf N s := by
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N :=
    inferInstanceAs (SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N)
  ext x
  have := AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme N s x
  simp only [KLOS.Bertini.zeroLocus, zeroSetOf, Set.mem_compl_iff, this, not_not]
  rfl

theorem isGeneric_disjoint [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] [∀ i, FiniteDimensional k (Stacks.Bertini.globalSections k f (M i))]
    (Z : Set X) (hZ : IsClosed Z) (hgood : ∃ s : ∀ i, Γ(M i, ⊤), Disjoint (ciSet M s) Z) :
    IsGeneric f M {s | Disjoint (ciSet M s) Z} := by
  classical
  haveI : ∀ i, Stacks.Ample.IsInvertibleModule X (M i) := fun i => inferInstance
  let V : ∀ i, KLOS.Bertini.LinSys f (M i) := fun _ => ⊤
  haveI : ∀ i, FiniteDimensional k (V i) := fun i => inferInstance
  obtain ⟨s0, hs0⟩ := hgood
  have hlocus : ∀ (t : ∀ i, V i), (⋂ i, locus (t i)) = ciSet M (fun i => KLOS.Bertini.sec (t i)) := by
    intro t
    ext x
    simp only [Set.mem_iInter, ciSet, locus, sec]
    refine forall_congr' fun i => ?_
    exact Iff.of_eq (congrArg (x ∈ ·) (zeroLocus_eq_zeroSetOf' (M i) _))
  let s0' : ∀ i, V i := fun i => ⟨s0 i, trivial⟩
  have hs0' : Disjoint (ciSet M (fun i => KLOS.Bertini.sec (s0' i))) Z := hs0
  obtain ⟨U, hU⟩ := exists_isOpen_avoid f M V Z hZ
  have hne : U.1.Nonempty := by
    let p : Spec (.of k) := ⟨⊥, inferInstance⟩
    refine ⟨tuplePoint f M V s0' p, (hU s0' p).2 ?_⟩
    rw [hlocus]; exact hs0
  obtain ⟨P, hP0, hP⟩ := exists_poly_of_isOpen U hne
  let n : Fin r → ℕ := fun i => Module.finrank k (V i)
  let b : ∀ i, letI := kModule f (M i); Module.Basis (Fin (n i)) k Γ(M i, ⊤) :=
    fun i => by
      letI := kModule f (M i)
      exact (Module.finBasis k (V i)).map (Submodule.topEquiv (R := k) (M := Stacks.Bertini.globalSections k f (M i)))
  let φ : Idx f M V → (Σ i, Fin (n i)) := fun j => ⟨j.1, j.2.down⟩
  have hφ : Function.Injective φ := by
    rintro ⟨i, ⟨a⟩⟩ ⟨i', ⟨a'⟩⟩ h
    simp only [φ, Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  refine ⟨n, b, MvPolynomial.rename φ P, ?_, ?_⟩
  · intro h
    apply hP0
    apply MvPolynomial.rename_injective φ hφ
    simpa using h
  · intro s hs
    let t : ∀ i, V i := fun i => ⟨s i, trivial⟩
    have hcoord : (fun ij : Σ i, Fin (n i) =>
        letI := kModule f (M ij.1); (b ij.1).repr (s ij.1) ij.2) ∘ φ = tupleCoords f M V t := by
      funext j
      rfl
    rw [MvPolynomial.eval_rename, hcoord] at hs
    obtain ⟨p⟩ : Nonempty (Spec (.of k)) := ⟨⟨⊥, inferInstance⟩⟩
    have h1 : tuplePoint f M V t p ∈ U := hP (tupleCoords f M V t) hs p
    have h2 := (hU t p).1 h1
    rw [hlocus] at h2
    exact h2

end KLOS.Lsim.Avoid

end
