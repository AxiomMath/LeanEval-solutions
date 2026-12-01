module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.NielsenPairMoves
public import Mathlib.Algebra.Group.End

@[expose] public section

/-! Inner conjugations by words in a pair are elementary Nielsen sequences. -/

namespace Submission.NielsenPairMoves

variable {G H : Type*} [Group G] [Group H]

/-- A Nielsen sequence can be evaluated in any group. -/
theorem NielsenEquivalent.map {p q : G × G} (h : NielsenEquivalent p q) (f : G →* H) :
    NielsenEquivalent (f p.1, f p.2) (f q.1, f q.2) := by
  induction h with
  | refl p => exact NielsenEquivalent.refl _
  | swap x y => exact NielsenEquivalent.swap _ _
  | invert x y => simpa only [map_inv] using NielsenEquivalent.invert (f x) (f y)
  | shear x y n => simpa only [map_mul, map_zpow] using NielsenEquivalent.shear (f x) (f y) n
  | symm h ih => exact ih.symm
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Left multiplication by any integral power of the other entry is elementary. -/
theorem NielsenEquivalent.left_shear (x y : G) (n : ℤ) :
    NielsenEquivalent (x, y) (y ^ n * x, y) := by
  have h := (NielsenEquivalent.invert x y).trans
    ((NielsenEquivalent.shear x⁻¹ y (-n)).trans
      (NielsenEquivalent.invert (x⁻¹ * y ^ (-n)) y))
  simpa using h

/-- Conjugation by a power of the second entry is an explicit two-shear sequence. -/
theorem NielsenEquivalent.conjugate_second (x y : G) (n : ℤ) :
    NielsenEquivalent (x, y) (y ^ n * x * (y ^ n)⁻¹, y) := by
  simpa only [zpow_neg] using (NielsenEquivalent.left_shear x y n).trans
    (NielsenEquivalent.shear (y ^ n * x) y (-n))

/-- In particular both entries can be conjugated by the second entry. -/
theorem NielsenEquivalent.conjugate_pair_second (x y : G) :
    NielsenEquivalent (x, y) (y * x * y⁻¹, y * y * y⁻¹) := by
  simpa using NielsenEquivalent.conjugate_second x y 1

/-- Both entries can be conjugated by the first entry. -/
theorem NielsenEquivalent.conjugate_pair_first (x y : G) :
    NielsenEquivalent (x, y) (x * x * x⁻¹, x * y * x⁻¹) := by
  exact (NielsenEquivalent.swap x y).trans
    ((NielsenEquivalent.conjugate_pair_second y x).trans (NielsenEquivalent.swap _ _))

/-- Every simultaneous conjugation by an element of the generated subgroup
is already an elementary Nielsen sequence. -/
theorem NielsenEquivalent.conjugate_pair_of_mem (x y g : G)
    (hg : g ∈ generatedPair (x, y)) :
    NielsenEquivalent (x, y) (g * x * g⁻¹, g * y * g⁻¹) := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
      rcases Set.mem_insert_iff.mp hg with hg | hg
      · rw [hg]
        exact NielsenEquivalent.conjugate_pair_first x y
      · rw [Set.mem_singleton_iff.mp hg]
        exact NielsenEquivalent.conjugate_pair_second x y
  | one => simpa using NielsenEquivalent.refl (x, y)
  | mul g h hg hh ihg ihh =>
      have he := ihg.trans (ihh.map (MulAut.conj g).toMonoidHom)
      simpa [MulAut.conj_apply, mul_assoc] using he
  | inv g hg ih =>
      have he := (ih.map (MulAut.conj g⁻¹).toMonoidHom).symm
      simpa [MulAut.conj_apply, mul_assoc] using he

/-- A generating pair can be simultaneously conjugated by any ambient element
without leaving its elementary Nielsen class. -/
theorem NielsenEquivalent.conjugate_pair_of_generates (x y g : G)
    (hgen : generatedPair (x, y) = ⊤) :
    NielsenEquivalent (x, y) (g * x * g⁻¹, g * y * g⁻¹) :=
  NielsenEquivalent.conjugate_pair_of_mem x y g (hgen ▸ Subgroup.mem_top g)

end Submission.NielsenPairMoves
