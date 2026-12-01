module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalRationalPullbackL2

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalRationalPairing
open Complex MeasureTheory HyperbolicQuotient CompactQuotientL2 CuspidalZeroMode
open RationalCommensuratorSubgroup OriginalRationalPullbackL2
open scoped MatrixGroups Pointwise ComplexConjugate
variable {q : ℕ} [NeZero q]

/-- The actual rational branch pairs integrably with every original quotient vector. -/
theorem integrable_pair (χ : DirichletCharacter ℂ q) (g : GL (Fin 2) ℚ) (F G : DomainL2 q) :
    IntegrableOn (fun z => pullback χ g F z * conj (representative χ G z)) (gamma0Domain q) := by
  have hG : MemLp (representative χ G) 2 (volume.restrict (gamma0Domain q)) :=
    (memLp_congr_ae (representative_ae_domain χ G)).mpr (Lp.memLp G)
  exact (memLp χ g F).integrable_mul hG.star

/-- The transformed-domain pairing is genuinely integrable as well. -/
theorem integrable_changed_pair (χ : DirichletCharacter ℂ q) (g : GL (Fin 2) ℚ) (F G : DomainL2 q) :
    IntegrableOn (fun z => representative χ F z * conj (representative χ G ((real g)⁻¹ • z)))
      (real g • gamma0Domain q) := by
  apply ((measurePreserving_smul (real g) volume).integrableOn_image (measurableEmbedding_const_smul _)).mpr
  simpa only [Function.comp_def,inv_smul_smul,pullback] using integrable_pair χ g F G

omit [NeZero q] in
/-- Exact original per-branch change of domain, with the original inverse action and conjugation. -/
theorem change_domain (χ : DirichletCharacter ℂ q) (g : GL (Fin 2) ℚ) (F G : DomainL2 q) :
    (∫ z in gamma0Domain q, pullback χ g F z * conj (representative χ G z)) =
      ∫ z in real g • gamma0Domain q,
        representative χ F z * conj (representative χ G ((real g)⁻¹ • z)) := by
  change _ = ∫ z in (fun z : UpperHalfPlane => real g • z) '' gamma0Domain q,
    representative χ F z * conj (representative χ G ((real g)⁻¹ • z))
  rw [(measurePreserving_smul (real g) volume).setIntegral_image_emb (measurableEmbedding_const_smul _)]
  simp only [inv_smul_smul,pullback]

/-- The actual L² inner product of a rational branch has the transformed-domain integral formula. -/
theorem inner_change_domain (χ : DirichletCharacter ℂ q) (g : GL (Fin 2) ℚ) (F G : DomainL2 q) :
    inner ℂ G ((memLp χ g F).toLp (pullback χ g F)) =
      ∫ z in real g • gamma0Domain q,
        representative χ F z * conj (representative χ G ((real g)⁻¹ • z)) := by
  rw [← change_domain χ g F G,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp χ g F).coeFn_toLp,representative_ae_domain χ G] with z hz hG
  rw [hz,← hG]
  simp only [RCLike.inner_apply]

end DirichletWeylBound.OriginalRationalPairing
