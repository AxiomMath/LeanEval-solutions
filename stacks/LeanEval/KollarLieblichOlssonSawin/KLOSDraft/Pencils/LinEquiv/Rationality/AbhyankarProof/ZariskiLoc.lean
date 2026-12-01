module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

set_option maxSynthPendingDepth 3

/-!
# Localization of a subring of a field at a prime, as a subring of the field

For a subring `R ⊆ K` and a prime ideal `P` of `R`, `locSub R P = {z ∈ K | ∃ a b ∈ R, b ∉ P, z b = a}`
is `R_P` realized inside `K`; it is an `R`-algebra and `IsLocalization.AtPrime (locSub R P) P`.
-/

@[expose] public noncomputable section

universe u v

namespace KLOS.Abh

open IsLocalRing

variable {K : Type v} [Field K]

/-- The localization `R_P` of a subring `R ⊆ K` at a prime `P`, as a subring of `K`. -/
def locSub (R : Subring K) (P : Ideal R) [P.IsPrime] : Subring K where
  carrier := {z | ∃ a b : R, b ∉ P ∧ z * (b : K) = a}
  zero_mem' := ⟨0, 1, fun h => (Ideal.IsPrime.ne_top ‹_›) (P.eq_top_of_isUnit_mem h isUnit_one),
    by simp⟩
  one_mem' := ⟨1, 1, fun h => (Ideal.IsPrime.ne_top ‹_›) (P.eq_top_of_isUnit_mem h isUnit_one),
    by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, hb, hz⟩ ⟨c, d, hd, hw⟩
    refine ⟨a * d + c * b, b * d, fun h => ?_, ?_⟩
    · rcases (Ideal.IsPrime.mem_or_mem ‹_› h) with h | h
      · exact hb h
      · exact hd h
    · push_cast
      linear_combination (d : K) * hz + (b : K) * hw
  neg_mem' := by
    rintro _ ⟨a, b, hb, hz⟩
    exact ⟨-a, b, hb, by push_cast; linear_combination -hz⟩
  mul_mem' := by
    rintro z1 z2 ⟨a, b, hb, hz⟩ ⟨c, d, hd, hw⟩
    refine ⟨a * c, b * d, fun h => ?_, ?_⟩
    · rcases (Ideal.IsPrime.mem_or_mem ‹_› h) with h | h
      · exact hb h
      · exact hd h
    · push_cast
      calc z1 * z2 * ((b : K) * d) = (z1 * (b : K)) * (z2 * (d : K)) := by ring
        _ = _ := by rw [hz, hw]

variable (R : Subring K) (P : Ideal R) [P.IsPrime]

theorem le_locSub : R ≤ locSub R P := by
  intro z hz
  exact ⟨⟨z, hz⟩, 1, fun h => (Ideal.IsPrime.ne_top ‹_›) (P.eq_top_of_isUnit_mem h isUnit_one),
    by simp⟩

instance : Algebra R (locSub R P) := (Subring.inclusion (le_locSub R P)).toAlgebra

theorem algebraMap_locSub (r : R) : ((algebraMap R (locSub R P) r : locSub R P) : K) = r := rfl

theorem isLocalization_locSub : IsLocalization.AtPrime (locSub R P) P := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, hb⟩
    have hb0 : (b : K) ≠ 0 := fun h => hb (by
      have : b = 0 := Subtype.ext h
      rw [this]; exact P.zero_mem)
    refine isUnit_iff_exists_inv.2 ⟨⟨(b : K)⁻¹, 1, b, hb, by simp [hb0]⟩, ?_⟩
    apply Subtype.ext
    change (b : K) * (b : K)⁻¹ = 1
    simp [hb0]
  · rintro ⟨z, a, b, hb, hz⟩
    refine ⟨(a, ⟨b, hb⟩), ?_⟩
    apply Subtype.ext
    change z * (b : K) = a
    exact hz
  · intro x y h
    refine ⟨1, ?_⟩
    have : (x : K) = y := congrArg (fun z : locSub R P => (z : K)) h
    have : x = y := Subtype.ext this
    simp [this]

instance locSub_isLocalRing : IsLocalRing (locSub R P) := by
  haveI := isLocalization_locSub R P
  exact IsLocalization.AtPrime.isLocalRing (locSub R P) P

theorem nonunits_mul_mem {W : ValuationSubring K} {a b : K} (ha : a ∈ W) (hb : b ∈ W.nonunits) :
    a * b ∈ W.nonunits := by
  obtain ⟨hbW, hbm⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 hb
  exact ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.2
    ⟨mul_mem ha hbW, Ideal.mul_mem_left _ (⟨a, ha⟩ : W) hbm⟩

theorem inv_mem_of_not_mem_nonunits {W : ValuationSubring K} {b : K} (hbW : b ∈ W)
    (hnu : b ∉ W.nonunits) : b⁻¹ ∈ W := by
  have hnm : (⟨b, hbW⟩ : W) ∉ maximalIdeal W := fun h =>
    hnu (ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.2 ⟨hbW, h⟩)
  obtain ⟨v, hv⟩ := (IsLocalRing.notMem_maximalIdeal.1 hnm).exists_right_inv
  have hb0 : b ≠ 0 := by
    rintro rfl
    have := congrArg (fun a : W => (a : K)) hv
    simp at this
  have : (v : K) = b⁻¹ := by
    have := congrArg (fun a : W => (a : K)) hv
    have h2 : b * (v : K) = 1 := this
    field_simp
    simpa [mul_comm] using h2
  exact this ▸ v.2

/-- `R_P ⊆ W` is dominated by `W` as soon as `R ⊆ W` and `P = R ∩ 𝔪_W`. -/
theorem locSub_dominated {W : ValuationSubring K} (hRW : R ≤ W.toSubring)
    (hP : ∀ r : R, r ∈ P ↔ (r : K) ∈ W.nonunits) : Dominated (locSub R P) W := by
  have hinv : ∀ b : R, b ∉ P → ((b : K)⁻¹ ∈ W) := fun b hb =>
    inv_mem_of_not_mem_nonunits (hRW b.2) (fun h => hb ((hP b).2 h))
  have hrep : ∀ z : locSub R P, ∃ a b : R, b ∉ P ∧ (z : K) = (a : K) * (b : K)⁻¹ := by
    rintro ⟨z, a, b, hb, hz⟩
    have hb0 : (b : K) ≠ 0 := fun h => hb (by
      have : b = 0 := Subtype.ext h
      rw [this]; exact P.zero_mem)
    exact ⟨a, b, hb, by simp only; field_simp; exact hz⟩
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨a, b, hb, hzab⟩ := hrep ⟨z, hz⟩
    change z ∈ W
    rw [show z = (a : K) * (b : K)⁻¹ from hzab]
    exact mul_mem (hRW a.2) (hinv b hb)
  · intro z hz_nu
    obtain ⟨a, b, hb, hzab⟩ := hrep z
    have haP : a ∈ P := by
      by_contra haP
      apply hz_nu
      have ha0 : (a : K) ≠ 0 := fun h => haP (by
        have : a = 0 := Subtype.ext h
        rw [this]; exact P.zero_mem)
      have hb0 : (b : K) ≠ 0 := fun h => hb (by
        have : b = 0 := Subtype.ext h
        rw [this]; exact P.zero_mem)
      refine isUnit_iff_exists_inv.2 ⟨⟨(b : K) * (a : K)⁻¹, b, a, haP, by field_simp⟩, ?_⟩
      apply Subtype.ext
      change (z : K) * ((b : K) * (a : K)⁻¹) = 1
      rw [hzab]
      field_simp
    have hmem : (z : K) ∈ W.nonunits := by
      rw [hzab, mul_comm]
      exact nonunits_mul_mem (hinv b hb) ((hP a).1 haP)
    exact hmem

theorem maximalIdeal_locSub (a b : R) (hP : P = Ideal.span {a, b}) :
    maximalIdeal (locSub R P) =
      Ideal.span {algebraMap R (locSub R P) a, algebraMap R (locSub R P) b} := by
  haveI := isLocalization_locSub R P
  have hmax : maximalIdeal (locSub R P) = Ideal.map (algebraMap R (locSub R P)) P :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal P (locSub R P)).symm
  rw [hmax, (congrArg (Ideal.map (algebraMap R (locSub R P))) hP).trans (Ideal.map_span _ _),
    Set.image_pair]

/-- `R_P` is a two-dimensional regular local ring when `R` is a Noetherian domain and `P = (a, b)`
strictly contains the nonzero prime `(a)`. -/
theorem locSub_regular [IsNoetherianRing R] (a b : R) (hP : P = Ideal.span {a, b})
    (ha : a ≠ 0) (hprime : (Ideal.span {a}).IsPrime) (hlt : Ideal.span {a} < P) :
    IsRegularLocalRing (locSub R P) ∧ ringKrullDim (locSub R P) = 2 := by
  haveI := isLocalization_locSub R P
  haveI : IsLocalRing (locSub R P) := IsLocalization.AtPrime.isLocalRing (locSub R P) P
  haveI : IsNoetherianRing (locSub R P) := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have hht : P.height = 2 := by
    apply le_antisymm
    · have := Ideal.height_le_spanFinrank P (Ideal.IsPrime.ne_top ‹_›)
      refine this.trans ?_
      have h2 : Submodule.spanFinrank P ≤ 2 := by
        rw [hP]
        calc _ ≤ ({a, b} : Set R).ncard :=
              Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)
          _ ≤ 2 := by
            refine (Set.ncard_insert_le a {b}).trans ?_
            simp
      exact_mod_cast h2
    · have h1 : (Ideal.span {a}).height + 1 ≤ P.height :=
        Ideal.height_add_one_le_of_lt_of_isPrime hlt
      have h0 : (⊥ : Ideal R).height + 1 ≤ (Ideal.span {a}).height :=
        Ideal.height_add_one_le_of_lt_of_isPrime (by
          rw [bot_lt_iff_ne_bot, Ne, Ideal.span_singleton_eq_bot]; exact ha)
      have hb : (⊥ : Ideal R).height = 0 := by simp
      rw [hb, zero_add] at h0
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ _ := (add_le_add_left h0 1).trans h1
  have hdim : ringKrullDim (locSub R P) = 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (locSub R P), hht]; rfl
  refine ⟨?_, hdim⟩
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
  rw [hdim]
  have hmax : maximalIdeal (locSub R P) = Ideal.map (algebraMap R (locSub R P)) P :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal P (locSub R P)).symm
  have hm2 : Ideal.map (algebraMap R (locSub R P)) P =
      Ideal.span (algebraMap R (locSub R P) '' {a, b}) :=
    (congrArg (Ideal.map (algebraMap R (locSub R P))) hP).trans (Ideal.map_span _ _)
  rw [hmax, hm2]
  calc ((Ideal.span (algebraMap R (locSub R P) '' {a, b})).spanFinrank : WithBot ℕ∞)
      ≤ ((algebraMap R (locSub R P) '' {a, b}).ncard : WithBot ℕ∞) := by
        exact_mod_cast Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)
    _ ≤ 2 := by
        have : (algebraMap R (locSub R P) '' {a, b}).ncard ≤ 2 := by
          rw [Set.image_pair]
          refine (Set.ncard_insert_le _ _).trans ?_
          simp
        exact_mod_cast this

end KLOS.Abh

end
