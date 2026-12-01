module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

/-! Splitting a group over the infinite cyclic image of a homomorphism. -/

namespace Submission.InfiniteCyclicRangeSplitting

noncomputable section

variable {G : Type*} [Group G]
variable (f : G →* Multiplicative ℤ) [Infinite f.range]

/-- The actual image has a generator with strictly positive integral degree. -/
theorem exists_positive_range_generator :
    ∃ g : f.range, 0 < (g : Multiplicative ℤ).toAdd ∧ Subgroup.zpowers g = ⊤ := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp
    (inferInstance : IsCyclic f.range)
  have horder : orderOf g = 0 :=
    Infinite.orderOf_eq_zero_of_forall_mem_zpowers (fun x => hg ▸ Subgroup.mem_top x)
  have hg1 : g ≠ 1 := by
    intro h
    simp [h] at horder
  have hgz : (g : Multiplicative ℤ).toAdd ≠ 0 := by
    intro hz
    apply hg1
    apply Subtype.ext
    exact congrArg Multiplicative.ofAdd hz
  by_cases hpos : 0 < (g : Multiplicative ℤ).toAdd
  · exact ⟨g, hpos, hg⟩
  · refine ⟨g⁻¹, ?_, ?_⟩
    · change 0 < -(g : Multiplicative ℤ).toAdd
      omega
    · rw [Subgroup.zpowers_inv, hg]

def positiveRangeGenerator : f.range := (exists_positive_range_generator f).choose

theorem positiveRangeGenerator_pos :
    0 < (positiveRangeGenerator f : Multiplicative ℤ).toAdd :=
  (exists_positive_range_generator f).choose_spec.1

theorem positiveRangeGenerator_zpowers :
    Subgroup.zpowers (positiveRangeGenerator f) = ⊤ :=
  (exists_positive_range_generator f).choose_spec.2

/-- Identify the actual infinite degree image with ℤ using its positive generator. -/
def rangeEquivInt : f.range ≃* Multiplicative ℤ :=
  (intEquivOfZPowersEqTop (positiveRangeGenerator f)
    (positiveRangeGenerator_zpowers f)).symm

theorem rangeEquivInt_positiveRangeGenerator :
    rangeEquivInt f (positiveRangeGenerator f) = Multiplicative.ofAdd 1 :=
  intEquivOfZPowersEqTop_symm_self (positiveRangeGenerator_zpowers f)

/-- The degree divided by a generator of its actual image. -/
def normalizedDegree : G →* Multiplicative ℤ :=
  (rangeEquivInt f).toMonoidHom.comp f.rangeRestrict

theorem normalizedDegree_surjective : Function.Surjective (normalizedDegree f) :=
  (rangeEquivInt f).surjective.comp f.rangeRestrict_surjective

theorem normalizedDegree_eq_one_iff (x : G) : normalizedDegree f x = 1 ↔ f x = 1 := by
  change rangeEquivInt f (f.rangeRestrict x) = 1 ↔ f x = 1
  rw [map_eq_one_iff (rangeEquivInt f) (rangeEquivInt f).injective]
  exact Subtype.ext_iff

/-- The normalized quotient retains the exact original degree kernel. -/
def degreeExtension : GroupExtension f.ker G (Multiplicative ℤ) where
  inl := f.ker.subtype
  rightHom := normalizedDegree f
  inl_injective := Subtype.val_injective
  range_inl_eq_ker_rightHom := by
    rw [Subgroup.range_subtype]
    ext x
    exact (normalizedDegree_eq_one_iff f x).symm
  rightHom_surjective := normalizedDegree_surjective f

/-- A chosen lift of the generator of the normalized quotient. -/
def stableLetter : G := (normalizedDegree_surjective f (Multiplicative.ofAdd 1)).choose

theorem normalizedDegree_stableLetter :
    normalizedDegree f (stableLetter f) = Multiplicative.ofAdd 1 :=
  (normalizedDegree_surjective f (Multiplicative.ofAdd 1)).choose_spec

theorem stableLetter_rangeRestrict :
    f.rangeRestrict (stableLetter f) = positiveRangeGenerator f := by
  apply (rangeEquivInt f).injective
  change normalizedDegree f (stableLetter f) = rangeEquivInt f (positiveRangeGenerator f)
  rw [normalizedDegree_stableLetter, rangeEquivInt_positiveRangeGenerator]

/-- The stable letter generates the entire original degree image. -/
theorem stableLetter_zpowers_range :
    Subgroup.zpowers (f (stableLetter f)) = f.range := by
  have h := congrArg (Subgroup.map f.range.subtype) (positiveRangeGenerator_zpowers f)
  rw [← stableLetter_rangeRestrict f] at h
  simpa [Subgroup.map_top] using h

theorem stableLetter_degree_pos : 0 < (f (stableLetter f)).toAdd := by
  have h := congrArg (fun g : f.range => (g : Multiplicative ℤ).toAdd)
    (stableLetter_rangeRestrict f)
  exact h.symm ▸ positiveRangeGenerator_pos f

/-- The strictly positive integral degree of the selected stable letter. -/
def positiveDegree : ℕ := (f (stableLetter f)).toAdd.toNat

theorem positiveDegree_pos : 0 < positiveDegree f := by
  dsimp only [positiveDegree]
  have := stableLetter_degree_pos f
  omega

theorem stableLetter_degree :
    f (stableLetter f) = Multiplicative.ofAdd (positiveDegree f : ℤ) := by
  apply Multiplicative.toAdd.injective
  change (f (stableLetter f)).toAdd = ((f (stableLetter f)).toAdd.toNat : ℤ)
  have := stableLetter_degree_pos f
  omega

def degreeSectionHom : Multiplicative ℤ →* G := zpowersHom G (stableLetter f)

theorem normalizedDegree_comp_section :
    (normalizedDegree f).comp (degreeSectionHom f) = MonoidHom.id _ := by
  rw [MonoidHom.ext_mint_iff]
  change normalizedDegree f (stableLetter f ^ (1 : ℤ)) = Multiplicative.ofAdd 1
  simpa only [zpow_one] using normalizedDegree_stableLetter f

/-- A genuine splitting, obtained without a finite-generation hypothesis. -/
def degreeSplitting : (degreeExtension f).Splitting where
  toMonoidHom := degreeSectionHom f
  rightInverse_rightHom := by
    intro z
    exact DFunLike.congr_fun (normalizedDegree_comp_section f) z

/-- Monodromy of the original kernel under the chosen stable letter. -/
def kernelMonodromy : MulAut f.ker :=
  (degreeSplitting f).conjAct (Multiplicative.ofAdd 1)

/-- The kernel monodromy is literally conjugation by the selected stable letter. -/
theorem kernelMonodromy_apply (n : f.ker) :
    (kernelMonodromy f n : G) = stableLetter f * n * (stableLetter f)⁻¹ := by
  have h := (degreeExtension f).inl_conjAct_comm
    (e := (degreeSplitting f) (Multiplicative.ofAdd 1)) (n := n)
  change (kernelMonodromy f n : G) =
    stableLetter f ^ (1 : ℤ) * n * (stableLetter f ^ (1 : ℤ))⁻¹ at h
  simpa only [zpow_one] using h

theorem splittingAction_eq_zpowersHom :
    (degreeSplitting f).conjAct = zpowersHom (MulAut f.ker) (kernelMonodromy f) := by
  rw [MonoidHom.ext_mint_iff]
  change kernelMonodromy f = kernelMonodromy f ^ (1 : ℤ)
  rw [zpow_one]

/-- Every group with an infinite cyclic image is a semidirect product of its
exact original kernel and an infinite cyclic group. -/
def degreeSemidirectEquiv :
    G ≃* f.ker ⋊[zpowersHom (MulAut f.ker) (kernelMonodromy f)] Multiplicative ℤ := by
  rw [← splittingAction_eq_zpowersHom f]
  exact (degreeSplitting f).semidirectProductMulEquiv.symm

end

end Submission.InfiniteCyclicRangeSplitting
