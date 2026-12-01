import Mathlib
import LeanEval.Chowla.ChowlaDraft.DerivativeExceptionalOverlap
import LeanEval.Chowla.ChowlaDraft.SharpModulusDegree
import LeanEval.Chowla.ChowlaDraft.UniformAffineFiberEnvelope
import LeanEval.Chowla.ChowlaDraft.UniformFiberDecay

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Uniform affine power saving

Uniform positive power saving for bounded-degree monic coprime affine pairs, conditional on the short-character theorem, with the sharp-interface and primitive-input variants.
-/

namespace ChowlaAndTwinPrimeOverFqT

open _root_.Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical ChowlaAndTwinPrimeOverFqT

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Separate linear bounds on the affine degrees control every combined residual modulus. -/
theorem natDegree_prod_residual_derivativeSupport_le_real
    (a M : ι → F[X]) (U : F[X]) (d : ℕ) (v : monicDerivativeSet F d) (A H : ℝ)
    (ha : ∀ i, ((a i).natDegree : ℝ) ≤ A*d)
    (hM : ∀ i, ((M i).natDegree : ℝ) ≤ H*d) :
    ((∏ i, derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i) /
      gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i)) U).natDegree : ℝ) ≤
      (Fintype.card ι : ℝ)*(1+A+3*H)*d := by
  have hraw := natDegree_prod_residual_derivativeSupport_le a M U v.val
    (natDegree_monicDerivativeSet_le v)
  have heach (i : ι) : (2*((M i).natDegree : ℝ)+(rationalDerivNumerator (a i) (M i)).natDegree) ≤
      (A+3*H)*d := by
    have hrat : ((rationalDerivNumerator (a i) (M i)).natDegree : ℝ) ≤
        (a i).natDegree+(M i).natDegree := by
      exact_mod_cast natDegree_rationalDerivNumerator_le (a i) (M i)
    nlinarith [ha i, hM i]
  calc
    _ ≤ (Fintype.card ι : ℝ)*d+
        ∑ i, (2*((M i).natDegree : ℝ)+(rationalDerivNumerator (a i) (M i)).natDegree) := by
      exact_mod_cast hraw
    _ ≤ (Fintype.card ι : ℝ)*d+∑ _i : ι, ((A+3*H)*d) :=
      add_le_add le_rfl (Finset.sum_le_sum (fun i _ => heach i))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

omit [Fintype ι] in
/-- The fixed cross product has a degree bound uniform over the affine data. -/
theorem natDegree_prod_cross_le_real (s : Finset (ι × ι)) (a M : ι → F[X])
    (d : ℕ) (A H : ℝ) (ha : ∀ i, ((a i).natDegree : ℝ) ≤ A*d)
    (hM : ∀ i, ((M i).natDegree : ℝ) ≤ H*d) :
    ((∏ ij ∈ s, derivativeCrossNumerator (a ij.1) (M ij.1) (a ij.2) (M ij.2)).natDegree : ℝ) ≤
      ((s.card : ℝ)*(A+3*H))*d := by
  have hprod := natDegree_prod_le s (fun ij =>
    derivativeCrossNumerator (a ij.1) (M ij.1) (a ij.2) (M ij.2))
  have hsum := sum_natDegree_derivativeCrossNumerator_le_real s a M d A H ha hM
  rw [Finset.sum_coe_sort s (fun ij : ι × ι =>
    ((derivativeCrossNumerator (a ij.1) (M ij.1) (a ij.2) (M ij.2)).natDegree : ℝ))] at hsum
  apply le_trans ?_ hsum
  exact_mod_cast hprod

variable [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]

/-- Uniform positive power saving for bounded-degree monic coprime affine pairs,
conditional on the explicit short-character theorem. The constants are chosen
before the degree and all affine data. -/
theorem exists_uniform_affine_power_saving_sharp_of_decay {C₀ : ℝ} (hC₀ : 0 < C₀)
    {η β : ℝ} (hdecay : QuadraticCharacterDecay F η β C₀) (hp : Odd p) (i₀ : ι) (A H : ℝ) (hA : 0≤ A) (hH : 0≤ H)
    (hη : 0<η) (hβ : 0<β) (hβhalf : β<1/2)
    (hsize : η*(Fintype.card ι : ℝ)*(max (1+2*H) (A+H)) ≤ 1/(p : ℝ)) :
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∀ (d : ℕ), 0< d → ∀ (a M : ι → F[X]),
      (∀ i, (a i).Monic) → (∀ i, (M i).Monic) →
      (∀ i, IsCoprime (M i) (a i)) →
      (∀ i, ((a i).natDegree : ℝ) ≤ A*d) →
      (∀ i, ((M i).natDegree : ℝ) ≤ H*d) →
      (∀ i, (a i).natDegree ≠ d+(M i).natDegree) →
      (∀ i j, i ≠ j → derivativeCrossNumerator (a i) (M i) (a j) (M j) ≠ 0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d}, ∏ i, moebius (a i+f.val*M i)‖ ≤
        C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  let q : ℝ := Nat.card F
  have hq : 1< q := by
    dsimp [q]
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using
      (Fintype.one_lt_card (α := F)) : 1< Nat.card F)
  have hq0 : 0< q := lt_trans zero_lt_one hq
  have hp0 := (Fact.out : p.Prime).pos
  have hp2 := (Fact.out : p.Prime).two_le
  have hp3 : 3≤ p := by
    have hpne : p≠2 := by
      intro h
      rw [h] at hp
      exact (by decide : ¬Odd (2 : ℕ)) hp
    omega
  have hpR : (0 : ℝ)< p := by exact_mod_cast hp0
  have hp3R : (3 : ℝ)≤ p := by exact_mod_cast hp3
  have hinv : 0<1/(p : ℝ) := one_div_pos.mpr hpR
  have hinv3 : 1/(p : ℝ)≤1/3 := one_div_le_one_div_of_le (by norm_num) hp3R
  let ρ := β/(4*(p : ℝ))
  let γ := ρ/2
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hρeq : ρ = (β/4)*(1/(p : ℝ)) := by dsimp [ρ]; ring
  have hρp : ρ≤1/(p : ℝ) := by rw [hρeq]; nlinarith
  have hγρ : γ<ρ := by dsimp [γ]; linarith
  have hgood : ρ<β/(p : ℝ) := by
    rw [hρeq]
    have hpos : 0<β*(1/(p : ℝ)) := mul_pos hβ hinv
    calc
      _ = (β*(1/(p : ℝ)))/4 := by ring
      _ < β*(1/(p : ℝ)) := by linarith
      _ = _ := by ring
  have hprincipal : 1/2+γ+1/(p : ℝ)<1 := by
    have hρsmall : ρ<1/8 := by rw [hρeq]; nlinarith
    dsimp [γ]
    linarith
  obtain ⟨δ, hδ, hsave⟩ := exists_uniform_fiber_saving hp0 hq hρ.le hρp hβ.le hγρ hprincipal hgood
  let s : Finset (ι × ι) := Finset.univ.filter (fun ij => ij.1≠ij.2)
  have hs : ∀ i j, i≠j → (i,j)∈s := fun i j hij => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  obtain ⟨Cov, hCov, hov⟩ := derivative_overlap_bound_of_affine_degree_bounds (F := F) (p := p)
    s A H γ hA hH hγ
  obtain ⟨Cpr, hCpr, hpr⟩ := principal_derivative_label_bound (F := F)
    (H+(s.card : ℝ)*(A+3*H)) γ (by positivity) hγ
  refine ⟨δ, hδ, Cov*q+Cpr*q+C₀, by positivity, ?_⟩
  intro d hd a M ha hM hcop hadeg hMdeg hgap hcross
  let t := (d+p-1)/p
  let L := uniformOverlapCutoff p ρ d
  let N : ℝ := Nat.card (monicDerivativeSet F d)
  let Q := ∏ ij ∈ s, derivativeCrossNumerator (a ij.1) (M ij.1) (a ij.2) (M ij.2)
  have hQ : Q≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro ij hij
    exact hcross ij.1 ij.2 (Finset.mem_filter.mp hij).2
  have hQdeg : ((M i₀).natDegree : ℝ)+Q.natDegree ≤
      (H+(s.card : ℝ)*(A+3*H))*d := by
    have h := natDegree_prod_cross_le_real s a M d A H hadeg hMdeg
    dsimp [Q]
    nlinarith [hMdeg i₀]
  have hL : L≤ t := (uniformOverlapCutoff_bounds hp0 hρ.le hρp d).2.2
  have hmod (v : monicDerivativeSet F d) :
      η*((∏ i, derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i) /
        gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i))
          (derivativeOverlapModulus s a M v.val)).natDegree : ℝ) ≤ t := by
    calc
      _ ≤ η*((Fintype.card ι : ℝ)*(max (1+2*H) (A+H))*d) := mul_le_mul_of_nonneg_left
        (natDegree_prod_residual_derivativeSupport_le_real_sharp a M _ d v A H hadeg hMdeg) hη.le
      _ ≤ (d : ℝ)/(p : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg (α := ℝ) d)
        calc _ = η*(Fintype.card ι : ℝ)*(max (1+2*H) (A+H))*d := by ring
          _ ≤ _ := h
          _ = _ := by ring
      _ ≤ (t : ℝ) := (ceil_div_cast_bounds hp0 d).1
  have hover := hov d L a M hd
    (fun ij hij => hcross ij.1 ij.2 (Finset.mem_filter.mp hij).2) hadeg hMdeg
  have hprin := hpr d (M i₀) Q (rationalDerivNumerator (a i₀) (M i₀)) (hM i₀) hQ hQdeg
  have henv := norm_tsum_monic_affine_le_fiber_envelope_of_decay hC₀.le hdecay hp
    i₀ s hs a M ha hM hcop d hd hgap L hL (fun v _ => hmod v)
  have hcard : N*q^(t : ℝ) = q^(d : ℝ) := by
    simpa only [N, t, q, Real.rpow_natCast, Nat.cast_mul, Nat.cast_pow] using
      congrArg (fun n : ℕ => (n : ℝ)) (card_monicDerivativeSet_mul_pow (F := F) (p := p) d)
  have hov' : (Nat.card {v : monicDerivativeSet F d //
      L≤(derivativeOverlapModulus s a M v.val).natDegree} : ℝ) ≤
      Cov*q^(γ*(d : ℝ))*N*q^(-(L : ℝ)) := by
    simpa only [L, min_uniformOverlapCutoff] using hover
  have hb := henv.trans (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add hov' hprin) (by positivity)) le_rfl)
  have hovnorm : (Cov*q^(γ*(d : ℝ))*N*q^(-(L : ℝ)))*q^t =
      Cov*q^((1+γ)*(d : ℝ)-(L : ℝ)) := by
    rw [← Real.rpow_natCast q t]
    calc
      _ = Cov*(N*q^(t : ℝ))*(q^(γ*(d : ℝ))*q^(-(L : ℝ))) := by ring
      _ = _ := by
        rw [hcard, ← Real.rpow_add hq0, mul_assoc, ← Real.rpow_add hq0]
        congr 2
        ring
  have hprnorm : (Cpr*q^((1/2+γ)*(d : ℝ)))*q^t =
      Cpr*q^((1/2+γ)*(d : ℝ)+(t : ℝ)) := by
    rw [← Real.rpow_natCast q t, mul_assoc, ← Real.rpow_add hq0]
  have hgnorm : N*(q^L*(C₀*q^((1-β)*(t : ℝ)))) =
      C₀*q^((d : ℝ)+(L : ℝ)-β*(t : ℝ)) := by
    rw [← Real.rpow_natCast q L,
      show (1-β)*(t : ℝ)=(t : ℝ)+(-β*(t : ℝ)) by ring, Real.rpow_add hq0]
    calc
      _ = C₀*(N*q^(t : ℝ))*(q^(L : ℝ)*q^(-β*(t : ℝ))) := by ring
      _ = _ := by
        rw [hcard, ← Real.rpow_add hq0, mul_assoc, ← Real.rpow_add hq0]
        congr 2
        ring
  apply hb.trans
  change (Cov*q^(γ*(d : ℝ))*N*q^(-(L : ℝ))+Cpr*q^((1/2+γ)*(d : ℝ)))*q^t +
    N*(q^L*(C₀*q^((1-β)*(t : ℝ)))) ≤ _
  rw [add_mul, hovnorm, hprnorm, hgnorm]
  exact hsave Cov Cpr C₀ hCov.le hCpr.le (by positivity) d

/-- Original sharp-interface API, with unchanged hypotheses and conclusion. -/
theorem exists_uniform_affine_power_saving_sharp (hbound : QuadraticShortCharacterBound F)
    (hp : Odd p) (i₀ : ι) (A H : ℝ) (hA : 0≤ A) (hH : 0≤ H)
    {η β : ℝ} (hη : 0<η) (hη1 : η≤1) (hβ : 0<β) (hβhalf : β<1/2)
    (hscale : Real.exp 1/η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (hsize : η*(Fintype.card ι : ℝ)*(max (1+2*H) (A+H)) ≤ 1/(p : ℝ)) :
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∀ (d : ℕ), 0< d → ∀ (a M : ι → F[X]),
      (∀ i, (a i).Monic) → (∀ i, (M i).Monic) →
      (∀ i, IsCoprime (M i) (a i)) →
      (∀ i, ((a i).natDegree : ℝ) ≤ A*d) →
      (∀ i, ((M i).natDegree : ℝ) ≤ H*d) →
      (∀ i, (a i).natDegree ≠ d+(M i).natDegree) →
      (∀ i j, i ≠ j → derivativeCrossNumerator (a i) (M i) (a j) (M j) ≠ 0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d}, ∏ i, moebius (a i+f.val*M i)‖ ≤
        C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  exact exists_uniform_affine_power_saving_sharp_of_decay (by positivity)
    (quadraticCharacterDecay_of_shortCharacterBound hbound hη hη1 hβhalf hscale)
    hp i₀ A H hA hH hη hβ hβhalf hsize

/-- The primitive estimate suffices with the same numerical hypotheses; its loss
is absorbed before choosing the uniform affine saving and constant. -/
theorem exists_uniform_affine_power_saving_sharp_of_primitive {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hbound : PrimitiveQuadraticShortBound F A₀)
    (hp : Odd p) (i₀ : ι) (A H : ℝ) (hA : 0≤ A) (hH : 0≤ H)
    {η β : ℝ} (hη : 0<η) (hη1 : η≤1) (hβ : 0<β) (hβhalf : β<1/2)
    (hscale : Real.exp 1/η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (hsize : η*(Fintype.card ι : ℝ)*(max (1+2*H) (A+H)) ≤ 1/(p : ℝ)) :
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∀ (d : ℕ), 0< d → ∀ (a M : ι → F[X]),
      (∀ i, (a i).Monic) → (∀ i, (M i).Monic) →
      (∀ i, IsCoprime (M i) (a i)) →
      (∀ i, ((a i).natDegree : ℝ) ≤ A*d) →
      (∀ i, ((M i).natDegree : ℝ) ≤ H*d) →
      (∀ i, (a i).natDegree ≠ d+(M i).natDegree) →
      (∀ i j, i ≠ j → derivativeCrossNumerator (a i) (M i) (a j) (M j) ≠ 0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d}, ∏ i, moebius (a i+f.val*M i)‖ ≤
        C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    intro h
    rw [h] at hp
    exact (by decide : ¬Odd (2 : ℕ)) hp
  obtain ⟨C₀,hC₀,hdecay⟩ := exists_quadraticCharacterDecay_of_primitive hA₀ hbound hF
    hη hη1 hβ hβhalf hscale
  exact exists_uniform_affine_power_saving_sharp_of_decay hC₀ hdecay hp i₀ A H hA hH
    hη (by positivity) (by linarith) hsize

/-- The earlier coarse degree-ratio hypothesis implies the sharp theorem. -/
theorem exists_uniform_affine_power_saving (hbound : QuadraticShortCharacterBound F)
    (hp : Odd p) (i₀ : ι) (A H : ℝ) (hA : 0≤ A) (hH : 0≤ H)
    {η β : ℝ} (hη : 0<η) (hη1 : η≤1) (hβ : 0<β) (hβhalf : β<1/2)
    (hscale : Real.exp 1/η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (hsize : η*(Fintype.card ι : ℝ)*(1+A+3*H) ≤ 1/(p : ℝ)) :
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∀ (d : ℕ), 0< d → ∀ (a M : ι → F[X]),
      (∀ i, (a i).Monic) → (∀ i, (M i).Monic) →
      (∀ i, IsCoprime (M i) (a i)) →
      (∀ i, ((a i).natDegree : ℝ) ≤ A*d) →
      (∀ i, ((M i).natDegree : ℝ) ≤ H*d) →
      (∀ i, (a i).natDegree ≠ d+(M i).natDegree) →
      (∀ i j, i ≠ j → derivativeCrossNumerator (a i) (M i) (a j) (M j) ≠ 0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d}, ∏ i, moebius (a i+f.val*M i)‖ ≤
        C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  apply exists_uniform_affine_power_saving_sharp hbound hp i₀ A H hA hH
    hη hη1 hβ hβhalf hscale
  apply le_trans ?_ hsize
  apply mul_le_mul_of_nonneg_left ?_ (mul_nonneg hη.le (Nat.cast_nonneg _))
  exact max_le (by linarith) (by linarith)

end ChowlaAndTwinPrimeOverFqT
