module
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinParitySelection
public import Mathlib.NumberTheory.DirichletCharacter.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CharacterMellinParity
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

lemma square : χ (-1)^2=1 := by
  rw [←map_pow,neg_one_sq,map_one]

/-- For original even parity, the selected axis agrees with even character parity. -/
lemma even_even (hχ : χ.Even) : MellinParitySelection.odd (χ (-1)) 1=false := by
  change χ (-1)=1 at hχ
  simp [MellinParitySelection.odd,hχ]

lemma even_odd (hχ : χ.Odd) : MellinParitySelection.odd (χ (-1)) 1=true := by
  change χ (-1)= -1 at hχ
  norm_num [MellinParitySelection.odd,hχ]

/-- For original odd parity the Gamma shift is the opposite of the character's shift. -/
lemma odd_even (hχ : χ.Even) : MellinParitySelection.odd (χ (-1)) (-1)=true := by
  change χ (-1)=1 at hχ
  norm_num [MellinParitySelection.odd,hχ]

lemma odd_odd (hχ : χ.Odd) : MellinParitySelection.odd (χ (-1)) (-1)=false := by
  change χ (-1)= -1 at hχ
  norm_num [MellinParitySelection.odd,hχ]

end DirichletWeylBound.CharacterMellinParity
