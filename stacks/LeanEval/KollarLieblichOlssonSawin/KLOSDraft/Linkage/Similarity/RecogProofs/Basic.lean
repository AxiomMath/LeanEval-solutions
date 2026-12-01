module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs

set_option maxSynthPendingDepth 3

/-!
# Basic facts on `primeDiv` and `LinSimilar` (helpers for `Recog.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Classical

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}}

theorem supp_primeDiv (x : CodimOne X) : Div.supp (primeDiv x) = closure {x.1} := by
  ext y
  simp only [Div.supp, Set.mem_iUnion, exists_prop]
  have : Function.support (primeDiv x) = {x} := by
    ext z
    by_cases h : z = x
    · subst h; simp [primeDiv]
    · simp [primeDiv, Pi.single_eq_of_ne h, h]
  rw [this]
  simp

variable [IsIntegral X] [IsLocallyNoetherian X]

theorem isPrincipal_zsmul {D : Div X} (h : IsPrincipal X D) (n : ℤ) : IsPrincipal X (n • D) := by
  induction n using Int.induction_on with
  | zero => simpa using IsPrincipal.zero
  | succ n ih => rw [add_smul, one_smul]; exact ih.add h
  | pred n ih => rw [sub_smul, one_smul]; exact ih.sub h

theorem linEquiv_zsmul {D D' : Div X} (h : LinEquiv X D D') (n : ℤ) :
    LinEquiv X (n • D) (n • D') := by
  unfold LinEquiv at *
  rw [← smul_sub]
  exact isPrincipal_zsmul h n

theorem linSimilar_symm {D₁ D₂ : Div X} (h : LinSimilar D₁ D₂) : LinSimilar D₂ D₁ := by
  obtain ⟨m₁, m₂, h1, h2, h⟩ := h
  exact ⟨m₂, m₁, h2, h1, h.symm⟩

theorem linSimilar_trans {D₁ D₂ D₃ : Div X} (h : LinSimilar D₁ D₂) (h' : LinSimilar D₂ D₃) :
    LinSimilar D₁ D₃ := by
  obtain ⟨m₁, m₂, h1, h2, e⟩ := h
  obtain ⟨n₂, n₃, g2, g3, e'⟩ := h'
  refine ⟨n₂ * m₁, m₂ * n₃, mul_ne_zero g2 h1, mul_ne_zero h2 g3, ?_⟩
  have a := linEquiv_zsmul e n₂
  have b := linEquiv_zsmul e' m₂
  rw [smul_smul, smul_smul] at a
  rw [smul_smul, smul_smul] at b
  rw [mul_comm m₂ n₂] at b
  exact a.trans b

end KLOS.Lsim

end
