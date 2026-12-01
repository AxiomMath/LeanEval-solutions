module

public import LeanEval.AbsoluteProfiniteRigidity.Basic
public import LeanEval.AbsoluteProfiniteRigidity.AbelianInvariants
public import LeanEval.AbsoluteProfiniteRigidity.OpenSubgroups

/-!
# Finite-index subgroups and profinite completions (nodes C1, C2; BMRS Prop 2.1, Lemma 2.4)

CFSG-free: these take a *topological* isomorphism of profinite completions.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission

open Group

/-- C1 (Prop 2.1 / Cor 2.2 / Lemma 2.3): a topological isomorphism of profinite completions of
finitely generated groups induces a bijection of finite-index subgroups preserving index,
inclusion, normality and conjugacy, such that corresponding subgroups again have topologically
isomorphic profinite completions. -/
theorem exists_subgroup_correspondence (G H : Type) [Group G] [Group H] [FG G] [FG H]
    (e : profiniteCompletion G ≃ₜ* profiniteCompletion H) :
    ∃ Φ : {A : Subgroup G // A.FiniteIndex} ≃ {B : Subgroup H // B.FiniteIndex},
      (∀ A, (Φ A).1.index = A.1.index) ∧
      (∀ A A', A.1 ≤ A'.1 ↔ (Φ A).1 ≤ (Φ A').1) ∧
      (∀ A, (Φ A).1.Normal ↔ A.1.Normal) ∧
      (∀ A A', (∃ g : G, A'.1 = A.1.map (MulAut.conj g).toMonoidHom) ↔
        (∃ h : H, (Φ A').1 = (Φ A).1.map (MulAut.conj h).toMonoidHom)) ∧
      (∀ A, Nonempty (profiniteCompletion A.1 ≃ₜ* profiniteCompletion (Φ A).1)) := by
  refine ⟨⟨PhiFun e, PhiFun e.symm, PhiFun_symm e, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro B
    have := PhiFun_symm e.symm B
    rwa [ContinuousMulEquiv.symm_symm] at this
  · intro A
    haveI := A.2
    show ((mapE e (cl G A.1)).comap (eta H)).index = A.1.index
    rw [index_comap_of_denseRange _ (denseRange_eta H) _ (isOpen_mapE e _ (cl_spec G A.1).1),
      index_mapE, index_cl]
  · intro A A'
    haveI := A.2
    haveI := A'.2
    haveI : (PhiFun e A).1.FiniteIndex := (PhiFun e A).2
    haveI : (PhiFun e A').1.FiniteIndex := (PhiFun e A').2
    simp only [Equiv.coe_fn_mk]
    rw [le_iff_cl_le G A.1 A'.1, le_iff_cl_le H (PhiFun e A).1 (PhiFun e A').1, cl_PhiFun,
      cl_PhiFun, mapE_le_iff]
  · intro A
    haveI := A.2
    haveI : (PhiFun e A).1.FiniteIndex := (PhiFun e A).2
    simp only [Equiv.coe_fn_mk]
    rw [(cl_spec H (PhiFun e A).1).2.2, cl_PhiFun, normal_mapE_iff, ← (cl_spec G A.1).2.2]
  · intro A A'
    haveI := A.2
    haveI := A'.2
    haveI : (PhiFun e A).1.FiniteIndex := (PhiFun e A).2
    haveI : (PhiFun e A').1.FiniteIndex := (PhiFun e A').2
    simp only [Equiv.coe_fn_mk]
    rw [conj_iff_cl G A.1 A'.1, conj_iff_cl H (PhiFun e A).1 (PhiFun e A').1, cl_PhiFun, cl_PhiFun]
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨e p, ?_⟩
      rw [← mapE_conj, hp]
    · rintro ⟨q, hq⟩
      refine ⟨e.symm q, ?_⟩
      have h1 : mapE e (cl G A'.1) = mapE e ((cl G A.1).map (MulAut.conj (e.symm q)).toMonoidHom) := by
        rw [mapE_conj, hq]; simp
      have := congrArg (mapE e.symm) h1
      rwa [mapE_symm, mapE_symm] at this
  · intro A
    haveI := A.2
    haveI : (PhiFun e A).1.FiniteIndex := (PhiFun e A).2
    obtain ⟨e1⟩ := exists_completionEquiv G A.1
    obtain ⟨e2⟩ := exists_restrictE e (cl G A.1) (cl H (PhiFun e A).1) (cl_PhiFun e A).symm
    obtain ⟨e3⟩ := exists_completionEquiv H (PhiFun e A).1
    exact ⟨(e1.trans e2).trans e3.symm⟩


/-- C2 (Lemma 2.4): finitely generated groups with topologically isomorphic profinite
completions have isomorphic abelianisations. -/
theorem abelianization_equiv (G H : Type) [Group G] [Group H] [FG G] [FG H]
    (e : profiniteCompletion G ≃ₜ* profiniteCompletion H) :
    Nonempty (Abelianization G ≃* Abelianization H) :=
  abelianization_equiv_aux G H e

end AbsoluteProfiniteRigidity.Submission
