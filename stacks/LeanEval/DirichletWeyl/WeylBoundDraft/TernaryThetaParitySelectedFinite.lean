module

public import LeanEval.DirichletWeyl.WeylBoundDraft.IntegralSplitParity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetRegularity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaParitySelectedFinite
open UpperHalfPlane Complex CongruenceSubgroup TernaryThetaLattice
variable {q : ℕ}

instance selectedDecidable (v : Fin 3→ℤ) : Decidable (IntegralSplitParity.selected v) :=
  inferInstanceAs (Decidable ((2:ℤ)∣v 1 ∧ (2:ℤ)∣v 2))

/-- The literal parity selector on the SAME original level-q² lattice. -/
def finite (χ : DirichletCharacter ℂ q) (v : Lattice (q*q)) : ℂ :=
  if IntegralSplitParity.selected v.val then χ (v.val 0:ZMod q) else 0

lemma finite_norm (χ : DirichletCharacter ℂ q) (v : Lattice (q*q)) :
    ‖finite χ v‖≤1 := by
  unfold finite
  split_ifs
  · exact DirichletCharacter.norm_le_one χ _
  · simp

lemma finite_norm_le (χ : DirichletCharacter ℂ q) (v : Lattice (q*q)) :
    ‖finite χ v‖≤‖χ (v.val 0:ZMod q)‖ := by
  unfold finite
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg (χ (v.val 0:ZMod q))

lemma finite_action (χ : DirichletCharacter ℂ q) (g : Gamma0 (q*q)) (v : Lattice (q*q)) :
    finite χ (action g v)=finite χ v := by
  have hs : IntegralSplitParity.selected (action g v).val ↔ IntegralSplitParity.selected v.val :=
    IntegralSplitParity.selected_conjugate_iff g.val v.val
  simp only [finite,hs,TernaryThetaRamifiedOddFinite.diagonal_residue]

/-- Indexing does not change either the lattice or its finite support. -/
def indexed (χ : DirichletCharacter ℂ q) (w : Fin 3→ℤ) : ℂ := finite χ (parameter (q*q) w)

lemma indexed_norm (χ : DirichletCharacter ℂ q) (w : Fin 3→ℤ) : ‖indexed χ w‖≤1 :=
  finite_norm χ _

lemma indexed_norm_le (χ : DirichletCharacter ℂ q) (w : Fin 3→ℤ) :
    ‖indexed χ w‖≤‖χ (w 0:ZMod q)‖ := finite_norm_le χ _

lemma indexed_eq (χ : DirichletCharacter ℂ q) (w : Fin 3→ℤ) :
    indexed χ w=if IntegralSplitParity.selected (parameter (q*q) w).val then χ (w 0:ZMod q) else 0 := rfl

end DirichletWeylBound.TernaryThetaParitySelectedFinite
