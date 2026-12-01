module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineThetaFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetRegularity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineFinite
open TernaryThetaLattice
variable {q : ℕ}

/-- The frozen affine support on the SAME lattice: b even, c and a-1 divisible by 2q². -/
abbrev finite (χ : DirichletCharacter ℂ q) (v : Lattice (q*q)) : ℂ := AffineThetaFinite.finite χ v

lemma finite_norm (χ : DirichletCharacter ℂ q) (v : Lattice (q*q)) : ‖finite χ v‖≤1 :=
  AffineThetaFinite.finite_norm χ v

lemma finite_norm_le (χ : DirichletCharacter ℂ q) (v : Lattice (q*q)) :
    ‖finite χ v‖≤‖χ (v.val 0:ZMod q)‖ := by
  classical
  unfold finite AffineThetaFinite.finite
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg (χ (v.val 0:ZMod q))

lemma finite_action (χ : DirichletCharacter ℂ q) (g : CongruenceSubgroup.Gamma0 (q*q))
    (v : Lattice (q*q)) : finite χ (action g v)=finite χ v := AffineThetaFinite.finite_action χ g v

abbrev indexed (χ : DirichletCharacter ℂ q) (w : Fin 3→ℤ) : ℂ := AffineThetaFinite.indexed χ w

lemma indexed_norm (χ : DirichletCharacter ℂ q) (w : Fin 3→ℤ) : ‖indexed χ w‖≤1 := finite_norm χ _

lemma indexed_norm_le (χ : DirichletCharacter ℂ q) (w : Fin 3→ℤ) :
    ‖indexed χ w‖≤‖χ (w 0:ZMod q)‖ := finite_norm_le χ _

end DirichletWeylBound.TernaryThetaAffineFinite
