module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineThetaFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddOrbitPeriods

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AffineFiniteComparison
open TernaryThetaLattice TernaryThetaEffectiveOrbits TernaryThetaPrincipalDomain
variable {q : ℕ}

abbrev condition (q : ℕ) (w : Fin 3→ℤ) : Prop :=
  AffineSplitSelector.selected (q*q) (parameter (q*q) w).val

lemma finite_norm_le (χ : DirichletCharacter ℂ q) (v : Lattice (q*q)) :
    ‖AffineThetaFinite.finite χ v‖≤‖χ (v.val 0:ZMod q)‖ := by
  classical
  unfold AffineThetaFinite.finite
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg (χ (v.val 0:ZMod q))

lemma indexed_norm_le (χ : DirichletCharacter ℂ q) (w : Fin 3→ℤ) :
    ‖AffineThetaFinite.indexed χ w‖≤‖χ (w 0:ZMod q)‖ := finite_norm_le χ _

lemma indexed_norm (χ : DirichletCharacter ℂ q) (w : Fin 3→ℤ) :
    ‖AffineThetaFinite.indexed χ w‖≤1 := AffineThetaFinite.finite_norm χ _

variable [NeZero q]

lemma condition_action (n : ℤ) (g : group (q*q)) (w : Fiber (q*q) 0 n) :
    condition q (g • w).val ↔ condition q w.val := by
  obtain ⟨a,rfl⟩ := projection_surjective (q*q) g
  change condition q (effectiveReindex (q*q) 0 (projection (q*q) a) w.val) ↔ _
  rw [effectiveReindex_projection]
  unfold condition
  rw [TernaryThetaRamifiedOddOrbitPeriods.parameter_reindex]
  exact AffineSplitSelector.conjugate_iff (q*q) (TernaryThetaDualAction.principal a) _

end DirichletWeylBound.AffineFiniteComparison
