module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ZariskiTuple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ClosedPts.Zariski

set_option maxSynthPendingDepth 3

/-!
# Zariski toolkit for `FreshPair`: avoiding finitely many proper subspaces

A nonempty Zariski-open subset of a finite-dimensional vector space over an infinite field
contains a vector outside any finite family of proper subspaces.
-/

@[expose] public noncomputable section

namespace KLOS.FreshPair

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem isZariskiOpen_ne_zero [FiniteDimensional k V] (φ : V →ₗ[k] k) :
    IsZariskiOpen (k := k) {v : V | φ v ≠ 0} := by
  classical
  let b := Module.finBasis k V
  let q : MvPolynomial (Fin (Module.finrank k V)) k :=
    ∑ i, MvPolynomial.C (φ (b i)) * MvPolynomial.X i
  have hqeval : ∀ v, MvPolynomial.eval (fun i => b.repr v i) q = φ v := by
    intro v
    simp only [q, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have h := congrArg φ (b.sum_repr v)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    simpa [mul_comm] using h
  have : ({v : V | φ v ≠ 0} : Set V)ᶜ = {v : V | ∀ p ∈ ({q} : Set _),
      MvPolynomial.eval (fun i => b.repr v i) p = 0} := by
    ext v
    simp [hqeval]
  unfold IsZariskiOpen
  rw [this]
  exact KLOS.isZariskiClosed_of_basis b _

theorem isZariskiOpen_compl_submodule [FiniteDimensional k V] (T : Submodule k V) :
    IsZariskiOpen (k := k) ((T : Set V)ᶜ) := by
  have : ((T : Set V)ᶜ) = ⋃ w : {w : V // w ∉ T},
      {v : V | (Classical.choose (Submodule.exists_dual_map_eq_bot_of_notMem w.2 inferInstance)) v ≠ 0} := by
    ext v
    simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · intro hv
      refine ⟨⟨v, hv⟩, ?_⟩
      exact (Classical.choose_spec (Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance)).1
    · rintro ⟨w, hw⟩ hvT
      obtain ⟨_, hφT⟩ := Classical.choose_spec
        (Submodule.exists_dual_map_eq_bot_of_notMem w.2 inferInstance)
      apply hw
      have : _ ∈ T.map (Classical.choose (Submodule.exists_dual_map_eq_bot_of_notMem w.2 inferInstance)) :=
        ⟨v, hvT, rfl⟩
      rw [hφT] at this
      simpa using this
  rw [this]
  exact KLOS.IsZariskiOpen.iUnion fun w => isZariskiOpen_ne_zero _

/-- A nonempty Zariski-open set contains a vector outside finitely many proper subspaces. -/
theorem exists_mem_isZariskiOpen_avoid [Infinite k] [FiniteDimensional k V] {ι : Type*}
    (s : Finset ι) (T : ι → Submodule k V) (hT : ∀ i ∈ s, T i ≠ ⊤) :
    ∀ {O : Set V}, IsZariskiOpen (k := k) O → O.Nonempty → ∃ v ∈ O, ∀ i ∈ s, v ∉ T i := by
  classical
  induction s using Finset.induction_on with
  | empty => intro O _ hne; obtain ⟨v, hv⟩ := hne; exact ⟨v, hv, by simp⟩
  | insert a s ha ih =>
    intro O hO hne
    obtain ⟨w, hwO, hwT⟩ := KLOS.exists_mem_not_mem_of_isZariskiOpen hO hne
      (hT a (Finset.mem_insert_self _ _))
    have hO' : IsZariskiOpen (k := k) (O ∩ (T a : Set V)ᶜ) :=
      KLOS.IsZariskiOpen.inter' hO (isZariskiOpen_compl_submodule _)
    obtain ⟨v, hv, hvs⟩ := ih (fun i hi => hT i (Finset.mem_insert_of_mem hi)) hO' ⟨w, hwO, hwT⟩
    refine ⟨v, hv.1, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hv.2
    · exact hvs i hi

end KLOS.FreshPair

end
