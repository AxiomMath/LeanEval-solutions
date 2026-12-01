module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexClassification
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexCocycleBound
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7IndexFiveBridge

@[expose] public section

/-!
# Coset actions and the low-index mod-power bound through twelve
-/

open Group

namespace Submission.Section7LowIndexBridge

open AbsoluteProfiniteRigidity.Section7AbelianQuotients
open AbsoluteProfiniteRigidity.Section7Presentation
open Submission.BianchiPresentationGenerators
open Submission.Section7CocycleLinear
open Submission.Section7IndexFive
open Submission.Section7LowIndexCertificates
open Submission.Section7LowIndexClassification
open Submission.Section7LowIndexCocycleBound
open Submission.Section7LowIndexModels
open Submission.Section7LowIndexSearch
open Submission.Section7PermutationTransitivity
open Submission.Section7PowerAbelianizationWitness

noncomputable section

/-- A transitive coset action, transported to `Fin n`, is classified by any
degree-`n` classifier for the six-relator presentation. -/
theorem bianchi_coset_action_classified {n : ℕ}
    (hn : n ≠ 0) (models : List (PermTriple n))
    (hclassify : ∀ a b c : Equiv.Perm (Fin n),
      SatisfiesRelators a b c → IsTransitiveTriple a b c →
        ∃ target ∈ models, ∃ e : Equiv.Perm (Fin n),
          IsConjugatingRelabelling e ⟨a, b, c⟩ target)
    (H : Subgroup PSL3) (hindex : H.index = n) :
    ∃ φ : (PSL3 ⧸ H) ≃ Fin n, ∃ target ∈ models,
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) x) = target.x ∧
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) y) = target.y ∧
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) z) = target.z := by
  let T := PSL3 ⧸ H
  have hindex0 : H.index ≠ 0 := by rw [hindex]; exact hn
  haveI : Finite T := Subgroup.index_ne_zero_iff_finite.mp hindex0
  haveI : Fintype T := Fintype.ofFinite T
  have hcard : Nat.card T = n := by
    rw [← H.index_eq_card]
    exact hindex
  let e₀ : T ≃ Fin n := (Finite.equivFin T).trans (finCongr hcard)
  let ρ : PSL3 →* Equiv.Perm T := MulAction.toPermHom PSL3 T
  let ψ : PSL3 →* Equiv.Perm (Fin n) :=
    e₀.permCongrHom.toMonoidHom.comp ρ
  have hrel : SatisfiesRelators (ψ x) (ψ y) (ψ z) :=
    satisfiesRelators_map bianchi_relators ψ
  have htrans : IsTransitiveTriple (ψ x) (ψ y) (ψ z) := by
    intro i j
    obtain ⟨g, hg⟩ :=
      MulAction.IsPretransitive.exists_smul_eq (M := PSL3) (α := T)
        (e₀.symm i) (e₀.symm j)
    refine ⟨ψ g, ?_, ?_⟩
    · have hgcl : g ∈ Subgroup.closure ({x, y, z} : Set PSL3) := by
        rw [bianchi_generators]
        exact Subgroup.mem_top g
      have hmap : ψ g ∈
          Subgroup.map ψ (Subgroup.closure ({x, y, z} : Set PSL3)) :=
        ⟨g, hgcl, rfl⟩
      rw [MonoidHom.map_closure] at hmap
      simpa only [Set.image_insert_eq, Set.image_singleton] using hmap
    · change e₀ (g • e₀.symm i) = j
      rw [hg, e₀.apply_symm_apply]
  obtain ⟨target, htarget, d, hd⟩ :=
    hclassify (ψ x) (ψ y) (ψ z) hrel htrans
  refine ⟨e₀.trans d, target, htarget, ?_⟩
  rcases hd with ⟨hdx, hdy, hdz⟩
  constructor
  · change d.permCongr (e₀.permCongr (ρ x)) = target.x
    exact hdx
  constructor
  · change d.permCongr (e₀.permCongr (ρ y)) = target.y
    exact hdy
  · change d.permCongr (e₀.permCongr (ρ z)) = target.z
    exact hdz

theorem bianchi_index_six_coset_action_classified
    (H : Subgroup PSL3) (hindex : H.index = 6) :
    ∃ φ : (PSL3 ⧸ H) ≃ Fin 6, ∃ target ∈ degreeSixModels,
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) x) = target.x ∧
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) y) = target.y ∧
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) z) = target.z :=
  bianchi_coset_action_classified (by norm_num) degreeSixModels
    degreeSix_classification H hindex

theorem bianchi_index_seven_coset_action_classified
    (H : Subgroup PSL3) (hindex : H.index = 7) :
    ∃ φ : (PSL3 ⧸ H) ≃ Fin 7, ∃ target ∈ degreeSevenModels,
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) x) = target.x ∧
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) y) = target.y ∧
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) z) = target.z :=
  bianchi_coset_action_classified (by norm_num) degreeSevenModels
    degreeSeven_classification H hindex

theorem bianchi_index_eight_coset_action_classified
    (H : Subgroup PSL3) (hindex : H.index = 8) :
    ∃ φ : (PSL3 ⧸ H) ≃ Fin 8, ∃ target ∈ degreeEightModels,
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) x) = target.x ∧
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) y) = target.y ∧
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) z) = target.z :=
  bianchi_coset_action_classified (by norm_num) degreeEightModels
    degreeEight_classification H hindex

theorem bianchi_index_nine_coset_action_classified
    (H : Subgroup PSL3) (hindex : H.index = 9) :
    ∃ φ : (PSL3 ⧸ H) ≃ Fin 9, ∃ target ∈ degreeNineModels,
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) x) = target.x ∧
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) y) = target.y ∧
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) z) = target.z :=
  bianchi_coset_action_classified (by norm_num) degreeNineModels
    degreeNine_classification H hindex

theorem bianchi_index_ten_coset_action_classified
    (H : Subgroup PSL3) (hindex : H.index = 10) :
    ∃ φ : (PSL3 ⧸ H) ≃ Fin 10, ∃ target ∈ degreeTenModels,
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) x) = target.x ∧
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) y) = target.y ∧
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) z) = target.z :=
  bianchi_coset_action_classified (by norm_num) degreeTenModels
    degreeTen_classification H hindex

theorem no_bianchi_index_eleven_subgroup
    (H : Subgroup PSL3) : H.index ≠ 11 := by
  intro hindex
  have hclassify : ∀ a b c : Equiv.Perm (Fin 11),
      SatisfiesRelators a b c → IsTransitiveTriple a b c →
        ∃ target ∈ degreeElevenModels,
          ∃ e : Equiv.Perm (Fin 11),
            IsConjugatingRelabelling e ⟨a, b, c⟩ target := by
    intro a b c hrel htrans
    exact (degreeEleven_no_transitive_triple a b c hrel htrans).elim
  obtain ⟨_, target, htarget, _⟩ :=
    bianchi_coset_action_classified (by norm_num) degreeElevenModels
      hclassify H hindex
  simp [degreeElevenModels] at htarget

theorem bianchi_index_twelve_coset_action_classified
    (H : Subgroup PSL3) (hindex : H.index = 12) :
    ∃ φ : (PSL3 ⧸ H) ≃ Fin 12, ∃ target ∈ degreeTwelveModels,
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) x) = target.x ∧
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) y) = target.y ∧
      φ.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) z) = target.z :=
  bianchi_coset_action_classified (by norm_num) degreeTwelveModels
    degreeTwelve_classification H hindex

/-- A classified model carrying one of the existing cocycle certificates
gives the desired cardinality bound. -/
theorem modPowerAbelianization_le_of_classified_model
    (H : Subgroup PSL3) [Group.FG H] {p n : ℕ} (hp : 2 ≤ p)
    (φ : (PSL3 ⧸ H) ≃ Fin n) (target : PermTriple n)
    (hx : φ.permCongr
      (MulAction.toPermHom PSL3 (PSL3 ⧸ H) x) = target.x)
    (hy : φ.permCongr
      (MulAction.toPermHom PSL3 (PSL3 ⧸ H) y) = target.y)
    (hz : φ.permCongr
      (MulAction.toPermHom PSL3 (PSL3 ⧸ H) z) = target.z)
    (residual : Coordinate n → ZMod p)
    (hcertificate : HasCocycleCertificate p
      (generatorPermutation target.x target.y target.z) residual) :
    Nat.card (ModPowerAbelianization H p) ≤ p := by
  refine modPowerAbelianization_natCard_le_of_coset_certificate
    H hp φ (generatorPermutation target.x target.y target.z) ?_ residual hcertificate
  intro g
  fin_cases g
  · exact hx
  · exact hy
  · exact hz

private theorem degreeSix_certificate (target : PermTriple 6)
    (h : target ∈ degreeSixModels) :
    ∃ residual : Coordinate 6 → ZMod 3,
      HasCocycleCertificate 3
        (generatorPermutation target.x target.y target.z) residual := by
  simp [degreeSixModels] at h
  rcases h with rfl | rfl
  · exact ⟨residual6A, model6A_cocycleCertificate⟩
  · exact ⟨residual6B, model6B_cocycleCertificate⟩

private theorem degreeSeven_certificate (target : PermTriple 7)
    (h : target ∈ degreeSevenModels) :
    ∃ residual : Coordinate 7 → ZMod 2,
      HasCocycleCertificate 2
        (generatorPermutation target.x target.y target.z) residual := by
  simp [degreeSevenModels] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨residual7A, model7A_cocycleCertificate⟩
  · exact ⟨residual7B, model7B_cocycleCertificate⟩
  · exact ⟨residual7C, model7C_cocycleCertificate⟩
  · exact ⟨residual7D, model7D_cocycleCertificate⟩

private theorem degreeEight_certificate (target : PermTriple 8)
    (h : target ∈ degreeEightModels) :
    ∃ residual : Coordinate 8 → ZMod 2,
      HasCocycleCertificate 2
        (generatorPermutation target.x target.y target.z) residual := by
  simp [degreeEightModels] at h
  rcases h with rfl | rfl
  · exact ⟨residual8A, model8A_cocycleCertificate⟩
  · exact ⟨residual8B, model8B_cocycleCertificate⟩

private theorem degreeNine_certificate (target : PermTriple 9)
    (h : target ∈ degreeNineModels) :
    ∃ residual : Coordinate 9 → ZMod 3,
      HasCocycleCertificate 3
        (generatorPermutation target.x target.y target.z) residual := by
  simp [degreeNineModels] at h
  subst target
  exact ⟨residual9, model9_cocycleCertificate⟩

private theorem degreeTen_certificate (target : PermTriple 10)
    (h : target ∈ degreeTenModels) :
    ∃ residual : Coordinate 10 → ZMod 5,
      HasCocycleCertificate 5
        (generatorPermutation target.x target.y target.z) residual := by
  simp [degreeTenModels] at h
  subst target
  exact ⟨residual10, model10_cocycleCertificate⟩

private theorem degreeTwelve_certificate (target : PermTriple 12)
    (h : target ∈ degreeTwelveModels) :
    ∃ residual : Coordinate 12 → ZMod 7,
      HasCocycleCertificate 7
        (generatorPermutation target.x target.y target.z) residual := by
  simp [degreeTwelveModels] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨residual12A, model12A_cocycleCertificate⟩
  · exact ⟨residual12B, model12B_cocycleCertificate⟩
  · exact ⟨residual12C, model12C_cocycleCertificate⟩
  · exact ⟨residual12D, model12D_cocycleCertificate⟩
  · exact ⟨residual12E, model12E_cocycleCertificate⟩
  · exact ⟨residual12F, model12F_cocycleCertificate⟩
  · exact ⟨residual12G, model12G_cocycleCertificate⟩

theorem index_six_modPowerAbelianization_three_natCard_le
    (H : Subgroup PSL3) (hindex : H.index = 6) :
    Nat.card (ModPowerAbelianization H 3) ≤ 3 := by
  letI : Group.FG PSL3 := Submission.bianchiGroup_fg
  have hindex0 : H.index ≠ 0 := by rw [hindex]; norm_num
  letI : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr hindex0
  letI : Group.FG H := Subgroup.fg_of_index_ne_zero H
  obtain ⟨φ, target, htarget, hx, hy, hz⟩ :=
    bianchi_index_six_coset_action_classified H hindex
  obtain ⟨residual, hcertificate⟩ := degreeSix_certificate target htarget
  exact modPowerAbelianization_le_of_classified_model
    H (by norm_num) φ target hx hy hz residual hcertificate

theorem index_seven_modPowerAbelianization_two_natCard_le
    (H : Subgroup PSL3) (hindex : H.index = 7) :
    Nat.card (ModPowerAbelianization H 2) ≤ 2 := by
  letI : Group.FG PSL3 := Submission.bianchiGroup_fg
  have hindex0 : H.index ≠ 0 := by rw [hindex]; norm_num
  letI : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr hindex0
  letI : Group.FG H := Subgroup.fg_of_index_ne_zero H
  obtain ⟨φ, target, htarget, hx, hy, hz⟩ :=
    bianchi_index_seven_coset_action_classified H hindex
  obtain ⟨residual, hcertificate⟩ := degreeSeven_certificate target htarget
  exact modPowerAbelianization_le_of_classified_model
    H (by norm_num) φ target hx hy hz residual hcertificate

theorem index_eight_modPowerAbelianization_two_natCard_le
    (H : Subgroup PSL3) (hindex : H.index = 8) :
    Nat.card (ModPowerAbelianization H 2) ≤ 2 := by
  letI : Group.FG PSL3 := Submission.bianchiGroup_fg
  have hindex0 : H.index ≠ 0 := by rw [hindex]; norm_num
  letI : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr hindex0
  letI : Group.FG H := Subgroup.fg_of_index_ne_zero H
  obtain ⟨φ, target, htarget, hx, hy, hz⟩ :=
    bianchi_index_eight_coset_action_classified H hindex
  obtain ⟨residual, hcertificate⟩ := degreeEight_certificate target htarget
  exact modPowerAbelianization_le_of_classified_model
    H (by norm_num) φ target hx hy hz residual hcertificate

theorem index_nine_modPowerAbelianization_three_natCard_le
    (H : Subgroup PSL3) (hindex : H.index = 9) :
    Nat.card (ModPowerAbelianization H 3) ≤ 3 := by
  letI : Group.FG PSL3 := Submission.bianchiGroup_fg
  have hindex0 : H.index ≠ 0 := by rw [hindex]; norm_num
  letI : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr hindex0
  letI : Group.FG H := Subgroup.fg_of_index_ne_zero H
  obtain ⟨φ, target, htarget, hx, hy, hz⟩ :=
    bianchi_index_nine_coset_action_classified H hindex
  obtain ⟨residual, hcertificate⟩ := degreeNine_certificate target htarget
  exact modPowerAbelianization_le_of_classified_model
    H (by norm_num) φ target hx hy hz residual hcertificate

theorem index_ten_modPowerAbelianization_five_natCard_le
    (H : Subgroup PSL3) (hindex : H.index = 10) :
    Nat.card (ModPowerAbelianization H 5) ≤ 5 := by
  letI : Group.FG PSL3 := Submission.bianchiGroup_fg
  have hindex0 : H.index ≠ 0 := by rw [hindex]; norm_num
  letI : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr hindex0
  letI : Group.FG H := Subgroup.fg_of_index_ne_zero H
  obtain ⟨φ, target, htarget, hx, hy, hz⟩ :=
    bianchi_index_ten_coset_action_classified H hindex
  obtain ⟨residual, hcertificate⟩ := degreeTen_certificate target htarget
  exact modPowerAbelianization_le_of_classified_model
    H (by norm_num) φ target hx hy hz residual hcertificate

theorem index_twelve_modPowerAbelianization_seven_natCard_le
    (H : Subgroup PSL3) (hindex : H.index = 12) :
    Nat.card (ModPowerAbelianization H 7) ≤ 7 := by
  letI : Group.FG PSL3 := Submission.bianchiGroup_fg
  have hindex0 : H.index ≠ 0 := by rw [hindex]; norm_num
  letI : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr hindex0
  letI : Group.FG H := Subgroup.fg_of_index_ne_zero H
  obtain ⟨φ, target, htarget, hx, hy, hz⟩ :=
    bianchi_index_twelve_coset_action_classified H hindex
  obtain ⟨residual, hcertificate⟩ := degreeTwelve_certificate target htarget
  exact modPowerAbelianization_le_of_classified_model
    H (by norm_num) φ target hx hy hz residual hcertificate

/-- The presentation, checked transitive-action classification, and the 17
Schreier certificates discharge every index through the geometric bound
`12`. -/
theorem ambientLowIndexModPowerBound_twelve :
    AmbientLowIndexModPowerBound PSL3 12 := by
  intro d hd0 hdle
  by_cases hdle5 : d ≤ 5
  · exact ambientLowIndexModPowerBound_five d hd0 hdle5
  have hd : d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨
      d = 11 ∨ d = 12 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨3, by norm_num, ?_⟩
    intro H hH
    exact index_six_modPowerAbelianization_three_natCard_le H hH
  · refine ⟨2, by norm_num, ?_⟩
    intro H hH
    exact index_seven_modPowerAbelianization_two_natCard_le H hH
  · refine ⟨2, by norm_num, ?_⟩
    intro H hH
    exact index_eight_modPowerAbelianization_two_natCard_le H hH
  · refine ⟨3, by norm_num, ?_⟩
    intro H hH
    exact index_nine_modPowerAbelianization_three_natCard_le H hH
  · refine ⟨5, by norm_num, ?_⟩
    intro H hH
    exact index_ten_modPowerAbelianization_five_natCard_le H hH
  · refine ⟨2, by norm_num, ?_⟩
    intro H hH
    exact (no_bianchi_index_eleven_subgroup H hH).elim
  · refine ⟨7, by norm_num, ?_⟩
    intro H hH
    exact index_twelve_modPowerAbelianization_seven_natCard_le H hH

end

end Submission.Section7LowIndexBridge
