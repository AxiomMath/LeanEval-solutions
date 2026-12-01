import Mathlib
import LeanEval.Chowla.ChowlaDraft.AffineResidueRepair
import LeanEval.Chowla.ChowlaDraft.GoodResidueReduction

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Conditional reduction from fixed coprime monic affine correlations to fixed-shift Chowla. -/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial Filter UniqueFactorizationMonoid
open scoped BigOperators Asymptotics Classical

variable {F : Type*} [Field F]

/-- The monic-degree correlation of fixed affine forms with a common modulus. -/
noncomputable def affineDegreeCorrelation {k : ℕ} (P : F[X]) (a : Fin k → F[X])
    (d : ℕ) : ℤ :=
  ∑' g : {g : F[X] // g.Monic ∧ g.natDegree = d}, ∏ i, moebius (a i + g.val * P)

/-- The indicator-restricted residue sum is exactly the sum over monic quotients. -/
theorem monicResidueWeightSum_eq_quotient_sum {P : F[X]} (hP : P.Monic) {d : ℕ}
    (hd : P.natDegree ≤ d) (r : F[X]) (hr : r.degree < P.degree) (w : F[X] → ℤ) :
    monicResidueWeightSum P r w d =
      ∑' g : {g : F[X] // g.Monic ∧ g.natDegree = d - P.natDegree}, w (r + P * g.val) := by
  let A := {f : F[X] // f.Monic ∧ f.natDegree = d}
  let S : Set A := {f | f.val %ₘ P = r}
  let T := {f : F[X] // f.Monic ∧ f.natDegree = d ∧ f %ₘ P = r}
  let e : S ≃ T := {
    toFun := fun f => ⟨f.val.val, f.val.prop.1, f.val.prop.2, f.prop⟩
    invFun := fun f => ⟨⟨f.val, f.prop.1, f.prop.2.1⟩, f.prop.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  calc
    _ = ∑' f : S, w f.val.val := by
      simpa only [S, Set.indicator, Set.mem_ofPred_eq, monicResidueWeightSum] using
        (tsum_subtype S (fun f : A => w f.val)).symm
    _ = ∑' f : T, w f.val := e.tsum_eq (fun f : T => w f.val)
    _ = _ := (monicResidueEquiv hP hd r hr).symm.tsum_eq (fun f : T => w f.val) |>.symm

/-- A restricted fixed-shift correlation is an affine correlation in quotient degree. -/
theorem monicResidue_moebius_eq_affineDegreeCorrelation {P : F[X]} (hP : P.Monic)
    {d : ℕ} (hd : P.natDegree ≤ d) (r : F[X]) (hr : r.degree < P.degree)
    {k : ℕ} (h : Fin k → F[X]) :
    monicResidueWeightSum P r (fun f => ∏ i, moebius (f + h i)) d =
      affineDegreeCorrelation P (fun i => h i + r) (d - P.natDegree) := by
  rw [monicResidueWeightSum_eq_quotient_sum hP hd r hr]
  unfold affineDegreeCorrelation
  apply tsum_congr
  intro g
  apply Finset.prod_congr rfl
  intro i hi
  congr 1
  ring

/-- A common monomial multiple can be shifted from the quotient into every numerator. -/
theorem affineDegreeCorrelation_add_common_monomial {k : ℕ} (P : F[X])
    (a : Fin k → F[X]) {N d : ℕ} (hNd : N < d) :
    affineDegreeCorrelation P a d =
      affineDegreeCorrelation P (fun i => a i + P * X ^ N) d := by
  calc
    _ = ∑' g : {g : F[X] // g.Monic ∧ g.natDegree = d},
        ∏ i, moebius ((a i + P * X ^ N) + (g.val - X ^ N) * P) := by
      unfold affineDegreeCorrelation
      apply tsum_congr
      intro g
      apply Finset.prod_congr rfl
      intro i hi
      congr 1
      ring
    _ = _ := by
      simpa only [monicDegreeSubXPowEquiv_apply, affineDegreeCorrelation] using
        (monicDegreeSubXPowEquiv (F := F) N d hNd).tsum_eq
          (fun g => ∏ i, moebius ((a i + P * X ^ N) + g.val * P))

/-- A fixed downward degree shift preserves little-o relative to an increasing geometric scale. -/
theorem isLittleO_nat_sub_pow {E : Type*} [Norm E] {u : ℕ → E} {q : ℝ}
    (hq : 1 ≤ q) (hu : u =o[atTop] (fun d : ℕ => q ^ d)) (s : ℕ) :
    (fun d => u (d - s)) =o[atTop] (fun d : ℕ => q ^ d) := by
  have hs := hu.comp_tendsto (tendsto_sub_atTop_nat s)
  apply hs.trans_isBigO
  apply Asymptotics.isBigO_of_le
  intro d
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg
    (pow_nonneg (le_trans zero_le_one hq) _)]
  exact pow_le_pow_right₀ hq (Nat.sub_le _ _)

variable [Finite F]

/-- Fixed monic coprime affine cancellation implies cancellation in every good residue
of each fixed-shift tuple. The affine cancellation remains an explicit hypothesis. -/
theorem good_residue_isLittleO_of_fixed_affine {k : ℕ} (h : Fin k → F[X])
    (hh : Function.Injective h)
    (haffine : ∀ P : F[X], P.Monic → Irreducible P → ∀ a : Fin k → F[X],
      (∀ i, (a i).Monic) → (∀ i, IsCoprime P (a i)) →
      Function.Injective (fun i => (a i).derivative * P - a i * P.derivative) →
      affineDegreeCorrelation P a =o[atTop] (fun d : ℕ => (Nat.card F : ℝ)^d))
    {P : F[X]} (hP : P.Monic) (hiP : Irreducible P)
    (havoid : ∀ i j, h i ≠ h j → ¬P ∣ h i - h j)
    (r : degreeLT F P.natDegree) (hr : ∀ i, IsCoprime P (h i + r.val)) :
    monicResidueWeightSum P r.val (fun f => ∏ i, moebius (f + h i))
      =o[atTop] (fun d : ℕ => (Nat.card F : ℝ)^d) := by
  obtain ⟨N, hN⟩ := exists_common_monic_residue_shift h r.val hP
  let a : Fin k → F[X] := fun i => h i + r.val + P * X ^ N
  have hmon : ∀ i, (a i).Monic := fun i => (hN i).1
  have hcop : ∀ i, IsCoprime P (a i) := fun i => (hr i).add_mul_left_right _
  have hder : Function.Injective (fun i => (a i).derivative * P - a i * P.derivative) := by
    intro i j he
    by_contra hij
    exact affine_residue_repair_derivative_ne hiP
      (havoid i j (fun heq => hij (hh heq))) r.val N he
  have hc := haffine P hP hiP a hmon hcop hder
  have hq : 1 ≤ (Nat.card F : ℝ) := by exact_mod_cast (Nat.card_pos (α := F))
  have hs := isLittleO_nat_sub_pow hq hc P.natDegree
  have he : monicResidueWeightSum P r.val (fun f => ∏ i, moebius (f + h i)) =ᶠ[atTop]
      (fun d => affineDegreeCorrelation P a (d - P.natDegree)) := by
    filter_upwards [eventually_gt_atTop (P.natDegree + N)] with d hd
    have hPd : P.natDegree ≤ d := by omega
    have hNd : N < d - P.natDegree := by omega
    have hrdeg : r.val.degree < P.degree := by
      simpa only [degree_eq_natDegree hP.ne_zero] using mem_degreeLT.mp r.prop
    rw [monicResidue_moebius_eq_affineDegreeCorrelation hP hPd r.val hrdeg h]
    exact affineDegreeCorrelation_add_common_monomial P (fun i => h i + r.val) hNd
  exact hs.congr' he.symm Filter.EventuallyEq.rfl

/-- The fixed-shift degree correlation reduces to fixed common-prime affine correlations
whose numerators are monic, coprime to the modulus, and have distinct rational derivatives.
No affine cancellation theorem is asserted by this conditional implication. -/
theorem degreeCorrelation_isLittleO_of_fixed_affine {k : ℕ} (h : Fin k → F[X])
    (hh : Function.Injective h)
    (haffine : ∀ P : F[X], P.Monic → Irreducible P → ∀ a : Fin k → F[X],
      (∀ i, (a i).Monic) → (∀ i, IsCoprime P (a i)) →
      Function.Injective (fun i => (a i).derivative * P - a i * P.derivative) →
      affineDegreeCorrelation P a =o[atTop] (fun d : ℕ => (Nat.card F : ℝ)^d)) :
    Submission.ChowlaAndTwinPrimeOverFqT.degreeCorrelation h
      =o[atTop] (fun d : ℕ => (Nat.card F : ℝ)^d) := by
  apply degreeCorrelation_isLittleO_of_good_residues h
  intro P hP hiP havoid r hr
  exact good_residue_isLittleO_of_fixed_affine h hh haffine hP hiP havoid r hr

end ChowlaAndTwinPrimeOverFqT
