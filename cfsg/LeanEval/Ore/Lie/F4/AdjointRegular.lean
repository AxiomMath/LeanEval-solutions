module

public import LeanEval.Ore.Lie.F4.AdjointQuot

/-!
# Regular torus element in `AdjointQuotient τ K`

Hypotheses: `HeightBound τ B`, integers `c` with `∑ i, c i * cartan i j = d` (`0 < d`), and `s : Kˣ` with
`s ^ k ≠ 1` for `1 ≤ k ≤ 2B`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable {τ : Tag} {K : Type} [Field K]

/-- Image of the positive unipotent subgroup in the adjoint quotient. -/
@[expose] def adjU (τ : Tag) (K : Type) [Field K] : Subgroup (AdjointQuotient τ K) :=
  imgQ (adjointGroup τ K) (posUnipotent τ K)

/-- Image of the negative unipotent subgroup in the adjoint quotient. -/
@[expose] def adjV (τ : Tag) (K : Type) [Field K] : Subgroup (AdjointQuotient τ K) :=
  imgQ (adjointGroup τ K) (negUnipotent τ K)

/-- The regular torus element. -/
@[expose] def regH (τ : Tag) (K : Type) [Field K] (c : Fin τ.rank → ℤ) (s : Kˣ) :
    AdjointQuotient τ K :=
  QuotientGroup.mk ⟨torusProd τ K (regList τ K c s), torusProd_mem_adjointGroup _⟩

theorem regH_norm_U (c : Fin τ.rank → ℤ) (s : Kˣ) {x : AdjointQuotient τ K} (hx : x ∈ adjU τ K) :
    regH τ K c s * x * (regH τ K c s)⁻¹ ∈ adjU τ K :=
  imgQ_norm _ _ _ (fun _ hg => torusProd_conj_posUnipotent _ hg) hx

theorem regH_norm_V (c : Fin τ.rank → ℤ) (s : Kˣ) {x : AdjointQuotient τ K} (hx : x ∈ adjV τ K) :
    regH τ K c s * x * (regH τ K c s)⁻¹ ∈ adjV τ K :=
  imgQ_norm _ _ _ (fun _ hg => torusProd_conj_negUnipotent _ hg) hx

theorem char_ne {B : ℤ} (hB : HeightBound τ B) (c : Fin τ.rank → ℤ)
    (d : ℤ) (hd0 : 0 < d) (hc : ∀ j, ∑ i, c i * τ.cartan i j = d) (s : Kˣ)
    (hs : ∀ k : ℕ, 1 ≤ k → (k : ℤ) ≤ 2 * B * d → s ^ k ≠ 1) (a b : Label τ)
    (hab : a.weight ≠ b.weight) (hd : |a.weight - b.weight| ≤ 2 * B) :
    torusChar τ K (regList τ K c s) a.latticeWeight ≠
      torusChar τ K (regList τ K c s) b.latticeWeight := by
  rw [torusChar_regList c d hc, torusChar_regList c d hc, ← Label.weight_eq_height_latticeWeight,
    ← Label.weight_eq_height_latticeWeight]
  intro h
  have h' : s ^ (d * a.weight) = s ^ (d * b.weight) := Units.ext h
  have h2 : s ^ (d * a.weight - d * b.weight) = 1 := by
    rw [zpow_sub, h', mul_inv_cancel]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have h3 : s ^ (d * b.weight - d * a.weight) = 1 := by
      rw [← neg_sub, zpow_neg, h2, inv_one]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = d * b.weight - d * a.weight := ⟨(d * b.weight - d * a.weight).toNat, by
      have : 0 ≤ d * b.weight - d * a.weight := by nlinarith
      omega⟩
    rw [← hk, zpow_natCast] at h3
    exact hs k (by nlinarith) (by rw [abs_le] at hd; nlinarith) h3
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = d * a.weight - d * b.weight := ⟨(d * a.weight - d * b.weight).toNat, by
      have : 0 ≤ d * a.weight - d * b.weight := by nlinarith
      omega⟩
    rw [← hk, zpow_natCast] at h2
    exact hs k (by nlinarith) (by rw [abs_le] at hd; nlinarith) h2

theorem regH_cent_U {B : ℤ} (hB : HeightBound τ B) (c : Fin τ.rank → ℤ)
    (d : ℤ) (hd0 : 0 < d) (hc : ∀ j, ∑ i, c i * τ.cartan i j = d) (s : Kˣ)
    (hs : ∀ k : ℕ, 1 ≤ k → (k : ℤ) ≤ 2 * B * d → s ^ k ≠ 1) {x : AdjointQuotient τ K}
    (hx : x ∈ adjU τ K) (hcomm : regH τ K c s * x = x * regH τ K c s) : x = 1 := by
  refine imgQ_cent (adjointGroup τ K) (posUnipotent τ K)
    ⟨torusProd τ K (regList τ K c s), torusProd_mem_adjointGroup _⟩
    (fun _ hg => torusProd_conj_posUnipotent _ hg) ?_ hx hcomm
  intro g hg hgc
  refine eq_one_of_commute (regList τ K c s) (posU τ B) ?_ (posUnipotent_le_posU hB hg) (by simpa using congrArg Units.val hgc)
  intro a b hab
  have h1 := abs_le.1 (hB.abs_weight a)
  have h2 := abs_le.1 (hB.abs_weight b)
  unfold posU at hab
  refine char_ne hB c d hd0 hc s hs a b (by omega) ?_
  rw [abs_le]; constructor <;> omega

theorem regH_cent_V {B : ℤ} (hB : HeightBound τ B) (c : Fin τ.rank → ℤ)
    (d : ℤ) (hd0 : 0 < d) (hc : ∀ j, ∑ i, c i * τ.cartan i j = d) (s : Kˣ)
    (hs : ∀ k : ℕ, 1 ≤ k → (k : ℤ) ≤ 2 * B * d → s ^ k ≠ 1) {x : AdjointQuotient τ K}
    (hx : x ∈ adjV τ K) (hcomm : regH τ K c s * x = x * regH τ K c s) : x = 1 := by
  refine imgQ_cent (adjointGroup τ K) (negUnipotent τ K)
    ⟨torusProd τ K (regList τ K c s), torusProd_mem_adjointGroup _⟩
    (fun _ hg => torusProd_conj_negUnipotent _ hg) ?_ hx hcomm
  intro g hg hgc
  refine eq_one_of_commute (regList τ K c s) (posV τ B) ?_ (negUnipotent_le_posV hB hg) (by simpa using congrArg Units.val hgc)
  intro a b hab
  have h1 := abs_le.1 (hB.abs_weight a)
  have h2 := abs_le.1 (hB.abs_weight b)
  unfold posV at hab
  refine char_ne hB c d hd0 hc s hs a b (by omega) ?_
  rw [abs_le]; constructor <;> omega

end CFSG.LeanEval.Ore.Chev
