import Mathlib
import LeanEval.Chowla.ChowlaDraft.AffineChowlaReduction
import LeanEval.Chowla.ChowlaDraft.AffineGoodFiber
import LeanEval.Chowla.ChowlaDraft.FixedChowlaParameters
import LeanEval.Chowla.ChowlaDraft.FixedFiberMonicDecay
import LeanEval.Chowla.ChowlaDraft.FixedModulusDegree
import LeanEval.Chowla.ChowlaDraft.MobiusBounds
import LeanEval.Chowla.ChowlaDraft.PrincipalDerivativeLabels

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Fixed common-modulus affine Chowla, conditional on the geometric short-character bound. -/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial Filter UniqueFactorizationMonoid
open scoped BigOperators Asymptotics Classical ChowlaAndTwinPrimeOverFqT

variable {F : Type*} [Field F] [Fintype F]
    {p : ℕ} [Fact p.Prime] [CharP F p]

/-- For fixed coprime monic affine forms, the exact Chowla field-size threshold gives
degree-aspect cancellation assuming the short-character theorem. -/
theorem affineDegreeCorrelation_isLittleO_of_characterDecay
    {η β C : ℝ} (hC : 0 ≤ C) (hdecay : QuadraticCharacterDecay F η β C)
    (hp : Odd p) {k : ℕ} (hk : 1 ≤ k) (hη : 0 < η) (hβ : 0 < β)
    (hηk : η*(k : ℝ) < 1/(p : ℝ))
    (P : F[X]) (hP : P.Monic) (a : Fin k → F[X]) (ha : ∀ i, (a i).Monic)
    (hcop : ∀ i, IsCoprime P (a i))
    (hinj : Function.Injective (fun i => rationalDerivNumerator (a i) P)) :
    affineDegreeCorrelation P a =o[atTop] (fun d : ℕ => (Nat.card F : ℝ)^d) := by
  let q : ℝ := Nat.card F
  have hq1 : 1 < q := by
    dsimp [q]
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using
      (Fintype.one_lt_card (α := F)) : 1 < Nat.card F)
  have hp2 := (Fact.out : p.Prime).two_le
  have hp0 := (Fact.out : p.Prime).pos
  have hp3 : 3 ≤ p := by
    have hpne : p ≠ 2 := by
      intro he
      rw [he] at hp
      exact (by decide : ¬Odd (2 : ℕ)) hp
    omega
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hrate : (1/2+(1/12 : ℝ))+1/(p : ℝ)<1 := by
    have hdiv : 1/(p : ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hpR
    linarith
  let U := fixedOverlapModulus a (fun _ => P)
  have hU : U.Monic := monic_fixedOverlapModulus _ _
  let i₀ : Fin k := ⟨0, by omega⟩
  let c := rationalDerivNumerator (a i₀) P
  let Bad : ∀ d, monicDerivativeSet F d → Prop :=
    fun d v => v ∈ principalDerivativeLabels d P U c
  obtain ⟨Cbad, hCbad, hbad⟩ := principal_derivative_label_bound_eventually (F := F)
    (1/12 : ℝ) (by norm_num)
  let Cgood := q^U.natDegree*C
  have hCgood : 0 ≤ Cgood := by dsimp [Cgood]; positivity
  have hb : ∀ᶠ d : ℕ in atTop,
      (Nat.card {v : monicDerivativeSet F d // Bad d v} : ℝ) ≤
        Cbad*q^((1/2+(1/12 : ℝ))*(d : ℝ)) := by
    filter_upwards [hbad P U hP hU.ne_zero] with d hd
    exact hd c
  let L : ℕ := ∑ i, (2*P.natDegree+(rationalDerivNumerator (a i) P).natDegree)
  have hsize := eventually_mul_affine_le_ceil_div hp0 hηk (L : ℝ)
  have hfits := eventually_le_ceil_div hp0 U.natDegree
  have hgaps : ∀ᶠ d : ℕ in atTop, ∀ i, (a i).natDegree ≠ d+P.natDegree := by
    apply Filter.eventually_all.mpr
    intro i
    filter_upwards [eventually_gt_atTop (a i).natDegree] with d hd
    omega
  have hg : ∀ᶠ d : ℕ in atTop, ∀ v : monicDerivativeSet F d, ¬Bad d v →
      ‖∑' s : degreeLT F ((d+p-1)/p),
        ∏ i, moebius (a i+((monicDerivativeRepresentative d v : F[X])+s.val^p)*P)‖ ≤
          Cgood*q^((1-β)*(((d+p-1)/p : ℕ) : ℝ)) := by
    filter_upwards [hsize, hfits, hgaps, eventually_gt_atTop 0] with d hd hfit hgap hdpos
    intro v hv
    have hdeg : η*((∏ i, fixedOverlapResidualSupport a (fun _ => P) v.val i).natDegree : ℝ) ≤
        (((d+p-1)/p : ℕ) : ℝ) := by
      have hle := natDegree_prod_fixedOverlapResidualSupport_monicDerivative_le a (fun _ => P) v
      have hleR : ((∏ i, fixedOverlapResidualSupport a (fun _ => P) v.val i).natDegree : ℝ) ≤
          (k : ℝ)*(d : ℝ)+(L : ℝ) := by
        exact_mod_cast (by simpa only [Fintype.card_fin] using hle)
      exact (mul_le_mul_of_nonneg_left hleR hη.le).trans hd
    have he : affineDerivNumerator (a i₀) P v.val = c+v.val*P^2 := by
      dsimp [affineDerivNumerator, c]
      ring
    have hgood : ¬(affineDerivNumerator (a i₀) P v.val ≠ 0 ∧
        oddRadical (affineDerivNumerator (a i₀) P v.val) ∣ P*U) := by
      simpa only [Bad, principalDerivativeLabels, Set.mem_ofPred_eq, he] using hv
    have h := norm_tsum_moebius_product_good_fiber_of_decay hC hdecay hp
      i₀ a P ha hP hcop hinj d hdpos hgap v hfit (fun _ => hdeg) hgood
    simpa only [Cgood, q, mul_assoc] using h
  exact isLittleO_monicDegree_of_fixed_fiber_bounds (p := p)
    (fun f => ∏ i, moebius (a i+f*P))
    (fun f => Submission.ChowlaAndTwinPrimeOverFqT.norm_prod_moebius_le_one _)
    Bad hq1 hrate hβ hCbad.le hCgood hb hg
/-- The original fixed-affine Chowla API, with its exact strict threshold. -/
theorem affineDegreeCorrelation_isLittleO_of_shortCharacterBound
    (hbound : QuadraticShortCharacterBound F) (hp : Odd p) {k : ℕ} (hk : 1 ≤ k)
    (hq : (p : ℝ)^2*(k : ℝ)^2*(Real.exp 1)^2 < (Nat.card F : ℝ))
    (P : F[X]) (hP : P.Monic) (a : Fin k → F[X]) (ha : ∀ i, (a i).Monic)
    (hcop : ∀ i, IsCoprime P (a i))
    (hinj : Function.Injective (fun i => rationalDerivNumerator (a i) P)) :
    affineDegreeCorrelation P a =o[atTop] (fun d : ℕ => (Nat.card F : ℝ)^d) := by
  obtain ⟨η,β,hη,hη1,hβ,hβhalf,hηk,hscale⟩ :=
    exists_fixed_chowla_parameters (Fact.out : p.Prime).two_le hk hq
  exact affineDegreeCorrelation_isLittleO_of_characterDecay (by positivity)
    (quadraticCharacterDecay_of_shortCharacterBound hbound hη hη1 hβhalf hscale)
    hp hk hη hβ hηk P hP a ha hcop hinj

/-- The literal primitive estimate suffices under the exact strict Chowla threshold. -/
theorem affineDegreeCorrelation_isLittleO_of_primitive
    {A : ℝ} (hA : 1 ≤ A) (hbound : PrimitiveQuadraticShortBound F A) (hp : Odd p) {k : ℕ} (hk : 1 ≤ k)
    (hq : (p : ℝ)^2*(k : ℝ)^2*(Real.exp 1)^2 < (Nat.card F : ℝ))
    (P : F[X]) (hP : P.Monic) (a : Fin k → F[X]) (ha : ∀ i, (a i).Monic)
    (hcop : ∀ i, IsCoprime P (a i))
    (hinj : Function.Injective (fun i => rationalDerivNumerator (a i) P)) :
    affineDegreeCorrelation P a =o[atTop] (fun d : ℕ => (Nat.card F : ℝ)^d) := by
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    intro h
    rw [h] at hp
    exact (by decide : ¬Odd (2 : ℕ)) hp
  obtain ⟨η,β,hη,hη1,hβ,hβhalf,hηk,hscale⟩ :=
    exists_fixed_chowla_parameters (Fact.out : p.Prime).two_le hk hq
  obtain ⟨C,hC,hdecay⟩ := exists_quadraticCharacterDecay_of_primitive hA hbound hF
    hη hη1 hβ hβhalf hscale
  exact affineDegreeCorrelation_isLittleO_of_characterDecay hC.le hdecay hp hk hη
    (by positivity) hηk P hP a ha hcop hinj

end ChowlaAndTwinPrimeOverFqT
