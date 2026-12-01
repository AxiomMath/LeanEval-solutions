module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7FiveCoverSelectorCore
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexBridge
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SelectorCertificates.ModFiveZero
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SelectorCertificates.ModFiveOne
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SelectorCertificates.CoverModTwo

@[expose] public section

/-!
# The normal-five selector

The checked low-index classification and the explicit mod-five and mod-two
Schreier certificates leave exactly the distinguished degree-twelve model.
-/

open Group

namespace Submission.Section7NormalFiveModelSelector

open AbsoluteProfiniteRigidity.Section7AbelianQuotients
open AbsoluteProfiniteRigidity.Section7Presentation
open Submission.BianchiPresentationGenerators
open Submission.FiniteIndexCompletionEquivalenceFiveTransport
open Submission.Section7CocycleLinear
open Submission.Section7FiveCoverSelectorCore
open Submission.Section7IndexFour
open Submission.Section7IndexFive
open Submission.Section7LowIndexBridge
open Submission.Section7LowIndexCocycleBound
open Submission.Section7LowIndexModels
open Submission.Section7LowIndexSearch
open Submission.Section7RelativeSisterModelTransport
open Submission.Section7SelectorCertificates
open Submission.Section7SisterCosetRelabelling

noncomputable section

/-- Package the three classified generator equalities as the corresponding
`Generator`-indexed permutation equality. -/
private theorem coset_generatorPermutation_eq_of_xyz
    {n : ℕ} (H : Subgroup PSL3) (phi : (PSL3 ⧸ H) ≃ Fin n)
    (target : PermTriple n)
    (hx : phi.permCongr
      (MulAction.toPermHom PSL3 (PSL3 ⧸ H) x) = target.x)
    (hy : phi.permCongr
      (MulAction.toPermHom PSL3 (PSL3 ⧸ H) y) = target.y)
    (hz : phi.permCongr
      (MulAction.toPermHom PSL3 (PSL3 ⧸ H) z) = target.z) :
    ∀ g,
      phi.permCongr
          (MulAction.toPermHom PSL3 (PSL3 ⧸ H) (bianchiGenerator g)) =
        (![target.x, target.y, target.z] :
          Generator → Equiv.Perm (Fin n)) g := by
  intro g
  fin_cases g
  · simpa [bianchiGenerator] using hx
  · simpa [bianchiGenerator] using hy
  · simpa [bianchiGenerator] using hz

/-- The normal index-five/rank-five witness singles out `model12F` among
all subgroups of index at most twelve. -/
theorem normalIndexFiveModTwoRankFiveSelectsModel12F :
    NormalIndexFiveModTwoRankFiveSelectsModel12F := by
  letI : Group.FG PSL3 := Submission.bianchiGroup_fg
  intro H hindex0 hindex_le hwitness
  letI : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr hindex0
  letI : Group.FG H := Subgroup.fg_of_index_ne_zero H
  have hcases :
      H.index = 1 ∨ H.index = 2 ∨ H.index = 3 ∨ H.index = 4 ∨
      H.index = 5 ∨ H.index = 6 ∨ H.index = 7 ∨ H.index = 8 ∨
      H.index = 9 ∨ H.index = 10 ∨ H.index = 11 ∨ H.index = 12 := by
    omega
  rcases hcases with hindex | hindex | hindex | hindex | hindex | hindex |
      hindex | hindex | hindex | hindex | hindex | hindex
  · letI : Finite (PSL3 ⧸ H) :=
      Subgroup.index_ne_zero_iff_finite.mp hindex0
    have hcard : Nat.card (PSL3 ⧸ H) = 1 := by
      rw [← H.index_eq_card]
      exact hindex
    let phi : (PSL3 ⧸ H) ≃ Fin 1 :=
      (Finite.equivFin (PSL3 ⧸ H)).trans (finCongr hcard)
    have hpermutation : ∀ g,
        phi.permCongr
            (MulAction.toPermHom PSL3 (PSL3 ⧸ H) (bianchiGenerator g)) =
          indexOnePermutation g := by
      intro g
      apply Equiv.ext
      intro i
      exact Subsingleton.elim _ _
    exact (not_normalIndexFiveModTwoRankFiveWitness_of_modFive_zeroCertificate
      H phi indexOnePermutation hpermutation
        indexOne_modFive_zeroCertificate hwitness).elim
  · exact (no_index_two_subgroup
      bianchi_relators bianchi_generators H hindex).elim
  · exact (not_normalIndexFiveModTwoRankFiveWitness_of_index_three
      H hindex hwitness).elim
  · obtain ⟨phi, hx, hy, hz⟩ :=
      bianchi_index_four_coset_action_normalForm H hindex
    have hpermutation : ∀ g,
        phi.permCongr
            (MulAction.toPermHom PSL3 (PSL3 ⧸ H) (bianchiGenerator g)) =
          indexFourPermutation g := by
      intro g
      fin_cases g
      · simpa [bianchiGenerator, indexFourPermutation] using hx
      · simpa [bianchiGenerator, indexFourPermutation] using hy
      · simpa [bianchiGenerator, indexFourPermutation] using hz
    exact (not_normalIndexFiveModTwoRankFiveWitness_of_modFive_zeroCertificate
      H phi indexFourPermutation hpermutation
        indexFour_modFive_zeroCertificate hwitness).elim
  · obtain ⟨phi, hx, hy, hz⟩ :=
      bianchi_index_five_coset_action_normalForm H hindex
    have hpermutation : ∀ g,
        phi.permCongr
            (MulAction.toPermHom PSL3 (PSL3 ⧸ H) (bianchiGenerator g)) =
          indexFivePermutation g := by
      intro g
      fin_cases g
      · simpa [bianchiGenerator, indexFivePermutation] using hx
      · simpa [bianchiGenerator, indexFivePermutation] using hy
      · simpa [bianchiGenerator, indexFivePermutation] using hz
    exact (not_normalIndexFiveModTwoRankFiveWitness_of_modFive_zeroCertificate
      H phi indexFivePermutation hpermutation
        indexFive_modFive_zeroCertificate hwitness).elim
  · obtain ⟨phi, target, htarget, hx, hy, hz⟩ :=
      bianchi_index_six_coset_action_classified H hindex
    have hpermutation :=
      coset_generatorPermutation_eq_of_xyz H phi target hx hy hz
    simp [degreeSixModels] at htarget
    rcases htarget with rfl | rfl
    · exact (not_normalIndexFiveModTwoRankFiveWitness_of_modFive_zeroCertificate
        H phi _ hpermutation model6A_modFive_zeroCertificate hwitness).elim
    · exact (not_normalIndexFiveModTwoRankFiveWitness_of_cover_twoCertificate
        H phi _ hpermutation model6BResidualFive
          model6B_modFive_oneCertificate cover6BResidualTwo
          cover6B_modTwo_twoCertificate hwitness).elim
  · obtain ⟨phi, target, htarget, hx, hy, hz⟩ :=
      bianchi_index_seven_coset_action_classified H hindex
    have hpermutation :=
      coset_generatorPermutation_eq_of_xyz H phi target hx hy hz
    simp [degreeSevenModels] at htarget
    rcases htarget with rfl | rfl | rfl | rfl
    · exact (not_normalIndexFiveModTwoRankFiveWitness_of_modFive_zeroCertificate
        H phi _ hpermutation model7A_modFive_zeroCertificate hwitness).elim
    · exact (not_normalIndexFiveModTwoRankFiveWitness_of_modFive_zeroCertificate
        H phi _ hpermutation model7B_modFive_zeroCertificate hwitness).elim
    · exact (not_normalIndexFiveModTwoRankFiveWitness_of_modFive_zeroCertificate
        H phi _ hpermutation model7C_modFive_zeroCertificate hwitness).elim
    · exact (not_normalIndexFiveModTwoRankFiveWitness_of_modFive_zeroCertificate
        H phi _ hpermutation model7D_modFive_zeroCertificate hwitness).elim
  · obtain ⟨phi, target, htarget, hx, hy, hz⟩ :=
      bianchi_index_eight_coset_action_classified H hindex
    have hpermutation :=
      coset_generatorPermutation_eq_of_xyz H phi target hx hy hz
    simp [degreeEightModels] at htarget
    rcases htarget with rfl | rfl
    · exact (not_normalIndexFiveModTwoRankFiveWitness_of_modFive_zeroCertificate
        H phi _ hpermutation model8A_modFive_zeroCertificate hwitness).elim
    · exact (not_normalIndexFiveModTwoRankFiveWitness_of_modFive_zeroCertificate
        H phi _ hpermutation model8B_modFive_zeroCertificate hwitness).elim
  · obtain ⟨phi, target, htarget, hx, hy, hz⟩ :=
      bianchi_index_nine_coset_action_classified H hindex
    have hpermutation :=
      coset_generatorPermutation_eq_of_xyz H phi target hx hy hz
    simp [degreeNineModels] at htarget
    subst target
    exact (not_normalIndexFiveModTwoRankFiveWitness_of_modFive_zeroCertificate
      H phi _ hpermutation model9_modFive_zeroCertificate hwitness).elim
  · obtain ⟨phi, target, htarget, hx, hy, hz⟩ :=
      bianchi_index_ten_coset_action_classified H hindex
    have hpermutation :=
      coset_generatorPermutation_eq_of_xyz H phi target hx hy hz
    simp [degreeTenModels] at htarget
    subst target
    exact (not_normalIndexFiveModTwoRankFiveWitness_of_cover_twoCertificate
      H phi _ hpermutation model10ResidualFive
        model10_modFive_oneCertificate cover10ResidualTwo
        cover10_modTwo_twoCertificate hwitness).elim
  · exact (no_bianchi_index_eleven_subgroup H hindex).elim
  · obtain ⟨phi, target, htarget, hx, hy, hz⟩ :=
      bianchi_index_twelve_coset_action_classified H hindex
    have hpermutation :=
      coset_generatorPermutation_eq_of_xyz H phi target hx hy hz
    simp [degreeTwelveModels] at htarget
    rcases htarget with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (not_normalIndexFiveModTwoRankFiveWitness_of_modFive_zeroCertificate
        H phi _ hpermutation model12A_modFive_zeroCertificate hwitness).elim
    · exact (not_normalIndexFiveModTwoRankFiveWitness_of_cover_twoCertificate
        H phi _ hpermutation model12BResidualFive
          model12B_modFive_oneCertificate cover12BResidualTwo
          cover12B_modTwo_twoCertificate hwitness).elim
    · exact (not_normalIndexFiveModTwoRankFiveWitness_of_modFive_zeroCertificate
        H phi _ hpermutation model12C_modFive_zeroCertificate hwitness).elim
    · exact (not_normalIndexFiveModTwoRankFiveWitness_of_modFive_zeroCertificate
        H phi _ hpermutation model12D_modFive_zeroCertificate hwitness).elim
    · exact (not_normalIndexFiveModTwoRankFiveWitness_of_modFive_zeroCertificate
        H phi _ hpermutation model12E_modFive_zeroCertificate hwitness).elim
    · exact ⟨phi, hx, hy, hz⟩
    · exact (not_normalIndexFiveModTwoRankFiveWitness_of_cover_twoCertificate
        H phi _ hpermutation model12GResidualFive
          model12G_modFive_oneCertificate cover12GResidualTwo
          cover12G_modTwo_twoCertificate hwitness).elim

end

end Submission.Section7NormalFiveModelSelector
