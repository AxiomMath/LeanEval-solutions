module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearch
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7InvolutionMatching
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7AbelianQuotients

@[expose] public section

/-!
# Classification of transitive actions in degrees six through twelve

The order-three generator is first conjugated to its cycle normal form.
The checked matching search then either supplies a proper invariant set or a
relabelling to one of the recorded models.  Transitivity rules out the first
alternative.
-/

namespace Submission.Section7LowIndexClassification

open AbsoluteProfiniteRigidity.Section7AbelianQuotients
open AbsoluteProfiniteRigidity.Section7Presentation
open Submission.Section7LowIndexModels
open Submission.Section7LowIndexSearch
open Submission.Section7InvolutionMatching (mem_compatibleInvolutions)
open Submission.Section7PermutationNormalization
open Submission.Section7PermutationTransitivity

noncomputable section

/-- Uniform logical bridge from cycle normalization and a successful finite
check to conjugacy with a recorded model. -/
theorem classified_of_normal_cycle {n : ℕ} (root : Fin n)
    (normals : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n))
    (hcheck : checkNormalForms root normals models = true)
    (a b c x : Equiv.Perm (Fin n))
    (hrel : SatisfiesRelators a b c)
    (htrans : IsTransitiveTriple a b c)
    (hxmem : x ∈ normals) (hxcube : x ^ 3 = 1)
    (hcycle : a.cycleType.card = x.cycleType.card) :
    ∃ target ∈ models, ∃ e : Equiv.Perm (Fin n),
      IsConjugatingRelabelling e ⟨a, b, c⟩ target := by
  obtain ⟨e, hea⟩ :=
    exists_permCongr_eq_of_cube_eq_one_of_cycleType_card_eq
      a x hrel.1 hxcube hcycle
  have hrel' := satisfiesRelators_map hrel
    e.permCongrHom.toMonoidHom
  have htrans' := isTransitiveTriple_permCongr e htrans
  change SatisfiesRelators (e.permCongr a) (e.permCongr b) (e.permCongr c) at hrel'
  rw [hea] at hrel' htrans'
  rcases classified_of_checkNormalForms root normals models hcheck
      x (e.permCongr b) (e.permCongr c) hxmem
      hrel'.2.1 hrel'.2.2.2.1 hrel'.2.2.1
      hrel'.2.2.2.2.1 hrel'.2.2.2.2.2 with
    hinvariant | ⟨target, htarget, d, hd⟩
  · exact (not_isTransitiveTriple_of_isProperInvariant
      ⟨x, e.permCongr b, e.permCongr c⟩ _ hinvariant htrans').elim
  · refine ⟨target, htarget, e.trans d, ?_⟩
    rcases hd with ⟨hdx, hdy, hdz⟩
    constructor
    · change d.permCongr (e.permCongr a) = target.x
      rw [hea]
      exact hdx
    constructor
    · change d.permCongr (e.permCongr b) = target.y
      exact hdy
    · change d.permCongr (e.permCongr c) = target.z
      exact hdz

/-- Package the logical output of a successful normal-form checker without
fixing the particular invariant set returned by that checker. -/
theorem normalFormLogicalOutcome_of_checkNormalForms {n : ℕ}
    (root : Fin n) (normals : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n))
    (hcheck : checkNormalForms root normals models = true)
    (x y z : Equiv.Perm (Fin n)) (hx : x ∈ normals)
    (hrel : SatisfiesRelators x y z) :
    NormalFormLogicalOutcome ⟨x, y, z⟩ models := by
  rcases classified_of_checkNormalForms root normals models hcheck
      x y z hx hrel.2.1 hrel.2.2.2.1 hrel.2.2.1
      hrel.2.2.2.2.1 hrel.2.2.2.2.2 with
    hinvariant | hrecorded
  · exact Or.inl ⟨checkedOrbit root ⟨x, y, z⟩, hinvariant⟩
  · exact Or.inr hrecorded

/-- Normalize the order-three generator and discharge the resulting normal
form through an arbitrary logical outcome certificate.  This is the
noncomputational counterpart of `classified_of_normal_cycle`, used when a
large normal form is certified by an explicit frontier rather than one
monolithic Boolean check. -/
theorem classified_of_normal_cycle_outcome {n : ℕ}
    (models : List (PermTriple n))
    (x a b c : Equiv.Perm (Fin n))
    (hrel : SatisfiesRelators a b c)
    (htrans : IsTransitiveTriple a b c)
    (hxcube : x ^ 3 = 1)
    (hcycle : a.cycleType.card = x.cycleType.card)
    (houtcome : ∀ y z, SatisfiesRelators x y z →
      NormalFormLogicalOutcome ⟨x, y, z⟩ models) :
    ∃ target ∈ models, ∃ e : Equiv.Perm (Fin n),
      IsConjugatingRelabelling e ⟨a, b, c⟩ target := by
  obtain ⟨e, hea⟩ :=
    exists_permCongr_eq_of_cube_eq_one_of_cycleType_card_eq
      a x hrel.1 hxcube hcycle
  have hrel' := satisfiesRelators_map hrel
    e.permCongrHom.toMonoidHom
  have htrans' := isTransitiveTriple_permCongr e htrans
  change SatisfiesRelators (e.permCongr a) (e.permCongr b) (e.permCongr c) at hrel'
  rw [hea] at hrel' htrans'
  obtain ⟨target, htarget, d, hd⟩ :=
    recordedRelabelling_of_normalFormLogicalOutcome_of_transitive
      ⟨x, e.permCongr b, e.permCongr c⟩ models htrans'
        (houtcome (e.permCongr b) (e.permCongr c) hrel')
  refine ⟨target, htarget, e.trans d, ?_⟩
  rcases hd with ⟨hdx, hdy, hdz⟩
  constructor
  · change d.permCongr (e.permCongr a) = target.x
    rw [hea]
    exact hdx
  constructor
  · change d.permCongr (e.permCongr b) = target.y
    exact hdy
  · change d.permCongr (e.permCongr c) = target.z
    exact hdz

def normalSix (k : Fin 3) : Equiv.Perm (Fin 6) :=
  ![1, normalSixOne, model6A.x] k

def normalSeven (k : Fin 3) : Equiv.Perm (Fin 7) :=
  ![1, normalSevenOne, model7A.x] k

def normalEight (k : Fin 3) : Equiv.Perm (Fin 8) :=
  ![1, normalEightOne, model8A.x] k

def normalNine (k : Fin 4) : Equiv.Perm (Fin 9) :=
  ![1, normalNineOne, normalNineTwo, model9.x] k

def normalTen (k : Fin 4) : Equiv.Perm (Fin 10) :=
  ![1, normalTenOne, normalTenTwo, model10.x] k

def normalEleven (k : Fin 4) : Equiv.Perm (Fin 11) :=
  ![1, normalElevenOne, normalElevenTwo, normalElevenThree] k

def normalTwelve (k : Fin 5) : Equiv.Perm (Fin 12) :=
  ![1, normalTwelveOne, normalTwelveTwo, model12A.x, model12B.x] k

theorem cycleType_card_of_cube {n : ℕ} (x : Equiv.Perm (Fin n)) (hx : x ^ 3 = 1) :
    3 * x.cycleType.card = x.support.card := by
  have hall : ∀ m ∈ x.cycleType, m = 3 := by
    intro m hm
    have h1 : m ∣ orderOf x := Equiv.Perm.dvd_of_mem_cycleType hm
    have h2 : orderOf x ∣ 3 := orderOf_dvd_of_pow_eq_one hx
    have h3 : 2 ≤ m := Equiv.Perm.two_le_of_mem_cycleType hm
    have h4 : m ∣ 3 := h1.trans h2
    have h5 : m ≤ 3 := Nat.le_of_dvd (by norm_num) h4
    interval_cases m <;> simp_all
  have hrep : x.cycleType = Multiset.replicate x.cycleType.card 3 := Multiset.eq_replicate_card.2 hall
  have := Equiv.Perm.sum_cycleType x
  rw [hrep] at this
  simp at this
  omega

theorem normalSix_data (k : Fin 3) :
    normalSix k ∈ degreeSixNormals ∧
    (normalSix k) ^ 3 = 1 ∧
    (normalSix k).cycleType.card = k := by
  have key : ∀ k : Fin 3, normalSix k ∈ degreeSixNormals ∧ (normalSix k) ^ 3 = 1 ∧ (normalSix k).support.card = 3 * (k : ℕ) := by
    intro k; fin_cases k <;> decide
  obtain ⟨h1, h2, h3⟩ := key k
  refine ⟨h1, h2, ?_⟩
  have := cycleType_card_of_cube _ h2
  omega

theorem normalSeven_data (k : Fin 3) :
    normalSeven k ∈ degreeSevenNormals ∧
    (normalSeven k) ^ 3 = 1 ∧
    (normalSeven k).cycleType.card = k := by
  have key : ∀ k : Fin 3, normalSeven k ∈ degreeSevenNormals ∧ (normalSeven k) ^ 3 = 1 ∧ (normalSeven k).support.card = 3 * (k : ℕ) := by
    intro k; fin_cases k <;> decide
  obtain ⟨h1, h2, h3⟩ := key k
  refine ⟨h1, h2, ?_⟩
  have := cycleType_card_of_cube _ h2
  omega

theorem normalEight_data (k : Fin 3) :
    normalEight k ∈ degreeEightNormals ∧
    (normalEight k) ^ 3 = 1 ∧
    (normalEight k).cycleType.card = k := by
  have key : ∀ k : Fin 3, normalEight k ∈ degreeEightNormals ∧ (normalEight k) ^ 3 = 1 ∧ (normalEight k).support.card = 3 * (k : ℕ) := by
    intro k; fin_cases k <;> decide
  obtain ⟨h1, h2, h3⟩ := key k
  refine ⟨h1, h2, ?_⟩
  have := cycleType_card_of_cube _ h2
  omega

theorem normalNine_data (k : Fin 4) :
    normalNine k ∈ degreeNineNormals ∧
    (normalNine k) ^ 3 = 1 ∧
    (normalNine k).cycleType.card = k := by
  have key : ∀ k : Fin 4, normalNine k ∈ degreeNineNormals ∧ (normalNine k) ^ 3 = 1 ∧ (normalNine k).support.card = 3 * (k : ℕ) := by
    intro k; fin_cases k <;> decide
  obtain ⟨h1, h2, h3⟩ := key k
  refine ⟨h1, h2, ?_⟩
  have := cycleType_card_of_cube _ h2
  omega

theorem normalTen_data (k : Fin 4) :
    normalTen k ∈ degreeTenNormals ∧
    (normalTen k) ^ 3 = 1 ∧
    (normalTen k).cycleType.card = k := by
  have key : ∀ k : Fin 4, normalTen k ∈ degreeTenNormals ∧ (normalTen k) ^ 3 = 1 ∧ (normalTen k).support.card = 3 * (k : ℕ) := by
    intro k; fin_cases k <;> decide
  obtain ⟨h1, h2, h3⟩ := key k
  refine ⟨h1, h2, ?_⟩
  have := cycleType_card_of_cube _ h2
  omega

theorem normalEleven_data (k : Fin 4) :
    normalEleven k ∈ degreeElevenNormals ∧
    (normalEleven k) ^ 3 = 1 ∧
    (normalEleven k).cycleType.card = k := by
  have key : ∀ k : Fin 4, normalEleven k ∈ degreeElevenNormals ∧ (normalEleven k) ^ 3 = 1 ∧ (normalEleven k).support.card = 3 * (k : ℕ) := by
    intro k; fin_cases k <;> decide
  obtain ⟨h1, h2, h3⟩ := key k
  refine ⟨h1, h2, ?_⟩
  have := cycleType_card_of_cube _ h2
  omega

theorem normalTwelve_data (k : Fin 5) :
    normalTwelve k ∈ degreeTwelveNormals ∧
    (normalTwelve k) ^ 3 = 1 ∧
    (normalTwelve k).cycleType.card = k := by
  have key : ∀ k : Fin 5, normalTwelve k ∈ degreeTwelveNormals ∧ (normalTwelve k) ^ 3 = 1 ∧ (normalTwelve k).support.card = 3 * (k : ℕ) := by
    intro k; fin_cases k <;> decide
  obtain ⟨h1, h2, h3⟩ := key k
  refine ⟨h1, h2, ?_⟩
  have := cycleType_card_of_cube _ h2
  omega

theorem degreeSix_classification
    (a b c : Equiv.Perm (Fin 6))
    (hrel : SatisfiesRelators a b c)
    (htrans : IsTransitiveTriple a b c) :
    ∃ target ∈ degreeSixModels, ∃ e : Equiv.Perm (Fin 6),
      IsConjugatingRelabelling e ⟨a, b, c⟩ target := by
  have hbound := three_mul_cycleType_card_le a hrel.1
  let k : Fin 3 := ⟨a.cycleType.card, by omega⟩
  rcases normalSix_data k with ⟨hmem, hcube, hcard⟩
  apply classified_of_normal_cycle 0 degreeSixNormals degreeSixModels
    degreeSix_search_certificate a b c (normalSix k)
    hrel htrans hmem hcube
  exact hcard.symm

theorem degreeSeven_classification
    (a b c : Equiv.Perm (Fin 7))
    (hrel : SatisfiesRelators a b c)
    (htrans : IsTransitiveTriple a b c) :
    ∃ target ∈ degreeSevenModels, ∃ e : Equiv.Perm (Fin 7),
      IsConjugatingRelabelling e ⟨a, b, c⟩ target := by
  have hbound := three_mul_cycleType_card_le a hrel.1
  let k : Fin 3 := ⟨a.cycleType.card, by omega⟩
  rcases normalSeven_data k with ⟨hmem, hcube, hcard⟩
  apply classified_of_normal_cycle_outcome degreeSevenModels
    (normalSeven k) a b c hrel htrans hcube hcard.symm
  intro y z hrel'
  generalize k = j at hrel' ⊢
  fin_cases j
  · apply normalFormLogicalOutcome_of_checkNormalForms
      0 degreeSevenEasyNormals degreeSevenModels
        degreeSeven_easy_search_certificate
    · simp [normalSeven, degreeSevenEasyNormals]
    · exact hrel'
  · apply degreeSeven_normalOne_terminalUpperGrid_outcome
    · exact mem_compatibleInvolutions _ _
        hrel'.2.1 hrel'.2.2.2.1
    · exact mem_compatibleInvolutions _ _
        hrel'.2.2.1 hrel'.2.2.2.2.1
    · exact hrel'.2.2.2.2.2
  · apply normalFormLogicalOutcome_of_checkNormalForms
      0 degreeSevenEasyNormals degreeSevenModels
        degreeSeven_easy_search_certificate
    · simp [normalSeven, degreeSevenEasyNormals]
    · exact hrel'

theorem degreeEight_classification
    (a b c : Equiv.Perm (Fin 8))
    (hrel : SatisfiesRelators a b c)
    (htrans : IsTransitiveTriple a b c) :
    ∃ target ∈ degreeEightModels, ∃ e : Equiv.Perm (Fin 8),
      IsConjugatingRelabelling e ⟨a, b, c⟩ target := by
  have hbound := three_mul_cycleType_card_le a hrel.1
  let k : Fin 3 := ⟨a.cycleType.card, by omega⟩
  rcases normalEight_data k with ⟨hmem, hcube, hcard⟩
  apply classified_of_normal_cycle_outcome degreeEightModels
    (normalEight k) a b c hrel htrans hcube hcard.symm
  intro y z hrel'
  generalize k = j at hrel' ⊢
  fin_cases j
  · apply normalFormLogicalOutcome_of_checkNormalForms
      0 degreeEightEasyNormals degreeEightModels
        degreeEight_easy_search_certificate
    · simp [normalEight, degreeEightEasyNormals]
    · exact hrel'
  · apply normalFormLogicalOutcome_of_checkNormalForms
      0 degreeEightEasyNormals degreeEightModels
        degreeEight_easy_search_certificate
    · simp [normalEight, degreeEightEasyNormals]
    · exact hrel'
  · apply degreeEight_modelA_terminalUpperGrid_outcome
    · exact mem_compatibleInvolutions _ _
        hrel'.2.1 hrel'.2.2.2.1
    · exact mem_compatibleInvolutions _ _
        hrel'.2.2.1 hrel'.2.2.2.2.1
    · exact hrel'.2.2.2.2.2

theorem degreeNine_classification
    (a b c : Equiv.Perm (Fin 9))
    (hrel : SatisfiesRelators a b c)
    (htrans : IsTransitiveTriple a b c) :
    ∃ target ∈ degreeNineModels, ∃ e : Equiv.Perm (Fin 9),
      IsConjugatingRelabelling e ⟨a, b, c⟩ target := by
  have hbound := three_mul_cycleType_card_le a hrel.1
  let k : Fin 4 := ⟨a.cycleType.card, by omega⟩
  rcases normalNine_data k with ⟨hmem, hcube, hcard⟩
  apply classified_of_normal_cycle_outcome degreeNineModels
    (normalNine k) a b c hrel htrans hcube hcard.symm
  intro y z hrel'
  generalize k = j at hrel' ⊢
  fin_cases j
  · apply normalFormLogicalOutcome_of_checkNormalForms
      0 degreeNineEasyNormals degreeNineModels
        degreeNine_easy_search_certificate
    · simp [normalNine, degreeNineEasyNormals]
    · exact hrel'
  · apply degreeNine_normalOne_terminalUpperGrid_outcome
    · exact mem_compatibleInvolutions _ _
        hrel'.2.1 hrel'.2.2.2.1
    · exact mem_compatibleInvolutions _ _
        hrel'.2.2.1 hrel'.2.2.2.2.1
    · exact hrel'.2.2.2.2.2
  · apply degreeNine_normalTwo_orbitPairUpperGrid_outcome
    · exact mem_compatibleInvolutions _ _
        hrel'.2.1 hrel'.2.2.2.1
    · exact mem_compatibleInvolutions _ _
        hrel'.2.2.1 hrel'.2.2.2.2.1
    · exact hrel'.2.2.2.2.2
  · apply degreeNine_model_centralizerUpperGrid_outcome
    · exact mem_compatibleInvolutions _ _
        hrel'.2.1 hrel'.2.2.2.1
    · exact mem_compatibleInvolutions _ _
        hrel'.2.2.1 hrel'.2.2.2.2.1
    · exact hrel'.2.2.2.2.2

theorem degreeTen_classification
    (a b c : Equiv.Perm (Fin 10))
    (hrel : SatisfiesRelators a b c)
    (htrans : IsTransitiveTriple a b c) :
    ∃ target ∈ degreeTenModels, ∃ e : Equiv.Perm (Fin 10),
      IsConjugatingRelabelling e ⟨a, b, c⟩ target := by
  have hbound := three_mul_cycleType_card_le a hrel.1
  let k : Fin 4 := ⟨a.cycleType.card, by omega⟩
  rcases normalTen_data k with ⟨hmem, hcube, hcard⟩
  apply classified_of_normal_cycle_outcome degreeTenModels
    (normalTen k) a b c hrel htrans hcube hcard.symm
  intro y z hrel'
  generalize k = j at hrel' ⊢
  fin_cases j
  · apply normalFormLogicalOutcome_of_checkNormalForms
      0 degreeTenEasyNormals degreeTenModels
        degreeTen_easy_search_certificate
    · simp [normalTen, degreeTenEasyNormals]
    · exact hrel'
  · apply normalFormLogicalOutcome_of_checkNormalForms
      0 degreeTenEasyNormals degreeTenModels
        degreeTen_easy_search_certificate
    · simp [normalTen, degreeTenEasyNormals]
    · exact hrel'
  · apply degreeTen_normalTwo_terminalUpperGrid_outcome
    · exact mem_compatibleInvolutions _ _
        hrel'.2.1 hrel'.2.2.2.1
    · exact mem_compatibleInvolutions _ _
        hrel'.2.2.1 hrel'.2.2.2.2.1
    · exact hrel'.2.2.2.2.2
  · apply normalFormLogicalOutcome_of_checkNormalForms
      0 degreeTenEasyNormals degreeTenModels
        degreeTen_easy_search_certificate
    · simp [normalTen, degreeTenEasyNormals]
    · exact hrel'

theorem degreeEleven_no_transitive_triple
    (a b c : Equiv.Perm (Fin 11))
    (hrel : SatisfiesRelators a b c) :
    ¬ IsTransitiveTriple a b c := by
  intro htrans
  have hbound := three_mul_cycleType_card_le a hrel.1
  let k : Fin 4 := ⟨a.cycleType.card, by omega⟩
  rcases normalEleven_data k with ⟨hmem, hcube, hcard⟩
  obtain ⟨target, htarget, _⟩ :=
    classified_of_normal_cycle_outcome degreeElevenModels
      (normalEleven k) a b c hrel htrans hcube hcard.symm (by
        intro y z hrel'
        generalize k = j at hrel' ⊢
        fin_cases j
        · apply normalFormLogicalOutcome_of_checkNormalForms
            0 degreeElevenEasyNormals degreeElevenModels
              degreeEleven_easy_search_certificate
          · simp [normalEleven, degreeElevenEasyNormals]
          · exact hrel'
        · apply degreeEleven_normalOne_terminalUpperGrid_outcome
          · exact mem_compatibleInvolutions _ _
              hrel'.2.1 hrel'.2.2.2.1
          · exact mem_compatibleInvolutions _ _
              hrel'.2.2.1 hrel'.2.2.2.2.1
          · exact hrel'.2.2.2.2.2
        · apply degreeEleven_normalTwo_orbitPairUpperGrid_outcome
          · exact mem_compatibleInvolutions _ _
              hrel'.2.1 hrel'.2.2.2.1
          · exact mem_compatibleInvolutions _ _
              hrel'.2.2.1 hrel'.2.2.2.2.1
          · exact hrel'.2.2.2.2.2
        · apply degreeEleven_normalThree_orbitPairUpperGrid_outcome
          · exact mem_compatibleInvolutions _ _
              hrel'.2.1 hrel'.2.2.2.1
          · exact mem_compatibleInvolutions _ _
              hrel'.2.2.1 hrel'.2.2.2.2.1
          · exact hrel'.2.2.2.2.2)
  simpa [degreeElevenModels] using htarget

theorem degreeTwelve_classification
    (a b c : Equiv.Perm (Fin 12))
    (hrel : SatisfiesRelators a b c)
    (htrans : IsTransitiveTriple a b c) :
    ∃ target ∈ degreeTwelveModels, ∃ e : Equiv.Perm (Fin 12),
      IsConjugatingRelabelling e ⟨a, b, c⟩ target := by
  have hbound := three_mul_cycleType_card_le a hrel.1
  let k : Fin 5 := ⟨a.cycleType.card, by omega⟩
  rcases normalTwelve_data k with ⟨hmem, hcube, hcard⟩
  apply classified_of_normal_cycle_outcome degreeTwelveModels
    (normalTwelve k) a b c hrel htrans hcube hcard.symm
  intro y z hrel'
  generalize k = j at hrel' ⊢
  fin_cases j
  · apply normalFormLogicalOutcome_of_checkNormalForms
      0 degreeTwelveEasyNormals degreeTwelveModels
        degreeTwelve_easy_search_certificate
    · simp [normalTwelve, degreeTwelveEasyNormals]
    · exact hrel'
  · apply degreeTwelve_normalOne_rootUpperGrid_outcome
    · exact mem_compatibleInvolutions _ _
        hrel'.2.1 hrel'.2.2.2.1
    · exact mem_compatibleInvolutions _ _
        hrel'.2.2.1 hrel'.2.2.2.2.1
    · exact hrel'.2.2.2.2.2
  · apply degreeTwelve_normalTwo_orbitPairUpperGrid_outcome
    · exact mem_compatibleInvolutions _ _
        hrel'.2.1 hrel'.2.2.2.1
    · exact mem_compatibleInvolutions _ _
        hrel'.2.2.1 hrel'.2.2.2.2.1
    · exact hrel'.2.2.2.2.2
  · apply degreeTwelve_explicitHardNormal_outcome
    · exact Or.inl rfl
    · exact mem_compatibleInvolutions _ _
        hrel'.2.1 hrel'.2.2.2.1
    · exact mem_compatibleInvolutions _ _
        hrel'.2.2.1 hrel'.2.2.2.2.1
    · exact hrel'.2.2.2.2.2
  · apply degreeTwelve_explicitHardNormal_outcome
    · exact Or.inr rfl
    · exact mem_compatibleInvolutions _ _
        hrel'.2.1 hrel'.2.2.2.1
    · exact mem_compatibleInvolutions _ _
        hrel'.2.2.1 hrel'.2.2.2.2.1
    · exact hrel'.2.2.2.2.2

end

end Submission.Section7LowIndexClassification
