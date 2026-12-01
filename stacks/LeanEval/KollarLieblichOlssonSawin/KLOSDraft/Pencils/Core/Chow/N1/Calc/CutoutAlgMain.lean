module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.CutoutAlgMod

set_option maxSynthPendingDepth 3

/-!
# Assembly of the cut-out theorem
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Chow.N1.Calc.Emb

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] [IsAlgClosed K] {m : ℕ}

/-- Point version: a form `F` of degree `s ≤ δ` in `I` not vanishing at `a`, provided some element of `I`
does not vanish at `a`. -/
theorem exists_form_of_point (I : Ideal (Poly m K)) (hI : I.IsPrime)
    (hh : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K))
    {d δ : ℕ} (hd : IsHilbDeg I d δ) (a : Fin (m + 1) → K) (f : Poly m K) (hf : f ∈ I)
    (hfa : MvPolynomial.eval a f ≠ 0) :
    ∃ (s : ℕ) (F : Poly m K), s ≤ δ ∧ F.IsHomogeneous s ∧ F ∈ I ∧ MvPolynomial.eval a F ≠ 0 := by
  obtain ⟨D⟩ := exists_nnData I hI hh
  -- the fibre is finite and does not contain `a`
  have hfin := D.fibre_finite a
  have hne : ∀ v ∈ (fun b => b - a) '' D.fibre a, v ≠ 0 := by
    rintro _ ⟨b, hb, rfl⟩ h0
    have : b = a := sub_eq_zero.1 h0
    subst this
    exact hfa (hb.1 f hf)
  obtain ⟨l, hl⟩ := exists_lin_avoid ((fun b => b - a) '' D.fibre a) (hfin.image _) hne
  set u : Poly m K := ∑ j, MvPolynomial.C (l j) * MvPolynomial.X j with hu_def
  have hu : u.IsHomogeneous 1 := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
    simpa using (MvPolynomial.isHomogeneous_C_mul_X (l j) j)
  have heval : ∀ b : Fin (m + 1) → K, MvPolynomial.eval b u = ∑ j, l j * b j := by
    intro b; simp [hu_def]
  have hs : (D.mp u).natDegree ≤ δ :=
    NNData.le_delta hh D hd u hu _ (D.mp_indep hI u)
  refine ⟨(D.mp u).natDegree, D.lift u (D.mp u), hs, D.lift_isHomogeneous hI hh u hu,
    (D.qmk_eq_zero_iff _).1 (D.qmk_lift u), ?_⟩
  intro h0
  rw [NNData.eval_lift] at h0
  obtain ⟨b, hb, hbu⟩ := D.exists_fibre_point hI a u h0
  apply hl (b - a) ⟨b, hb, rfl⟩
  have : ∑ j, l j * b j = ∑ j, l j * a j := by rw [← heval, ← heval, hbu]
  simp [mul_sub, Finset.sum_sub_distrib, this]

end KLOS.Chow.N1.Calc.Emb

end
