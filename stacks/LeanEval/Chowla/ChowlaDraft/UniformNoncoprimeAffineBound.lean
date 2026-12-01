import Mathlib
import LeanEval.Chowla.ChowlaDraft.NoncoprimeFiberEnvelope
import LeanEval.Chowla.ChowlaDraft.SharpAffineBound
import LeanEval.Chowla.ChowlaDraft.UniformAffineBound

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! A uniform saving exponent preceding every fixed bound on common-factor degrees. -/

namespace ChowlaAndTwinPrimeOverFqT

open _root_.Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical ChowlaAndTwinPrimeOverFqT

/-- Every fixed additive degree cost eventually fits between a strict-slope
uniform overlap cutoff and the derivative-fiber interval length. -/
theorem exists_uniformOverlapCutoff_add_le {p : ℕ} (hp : 0< p) {ρ : ℝ}
    (hρ : 0≤ρ) (hρp : ρ<1/(p : ℝ)) (J : ℕ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀≤ d → uniformOverlapCutoff p ρ d+J ≤ (d+p-1)/p := by
  have hk : 0<1/(p : ℝ)-ρ := sub_pos.mpr hρp
  obtain ⟨d₀, hd₀⟩ := exists_nat_ge ((J : ℝ)/(1/(p : ℝ)-ρ))
  refine ⟨d₀, ?_⟩
  intro d hd
  have hJd : (J : ℝ) ≤ (1/(p : ℝ)-ρ)*(d : ℝ) := by
    have hratio : (J : ℝ)/(1/(p : ℝ)-ρ) ≤ (d : ℝ) :=
      hd₀.trans (by exact_mod_cast hd)
    have h := (div_le_iff₀ hk).mp hratio
    nlinarith
  have hL := uniformOverlapCutoff_bounds hp hρ hρp.le d
  have ht := ceil_div_cast_bounds hp d
  have hsum : ((uniformOverlapCutoff p ρ d+J : ℕ) : ℝ) ≤ (((d+p-1)/p : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    simp only [div_eq_mul_inv] at ht hJd
    nlinarith [hL.2.1, ht.1]
  exact_mod_cast hsum

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- The saving exponent precedes every common-factor degree bound `J`.
The implied constant and eventual degree threshold may depend on `J`. -/
theorem exists_uniform_noncoprime_affine_power_saving_sharp_of_decay {C₀ : ℝ} (hC₀ : 0 < C₀)
    {η β : ℝ} (hdecay : QuadraticCharacterDecay F η β C₀) (hp : Odd p) (i₀ : ι) (A H : ℝ) (hA : 0≤ A) (hH : 0≤ H)
    (hη : 0<η) (hβ : 0<β) (hβhalf : β<1/2)
    (hsize : η*(Fintype.card ι : ℝ)*(max (1+2*H) (A+H)) ≤ 1/(p : ℝ)) :
    ∃ δ : ℝ, 0<δ ∧ ∀ J : ℕ, ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ (d : ℕ), d₀≤ d → 0< d → ∀ (B a M : ι → F[X]),
      (∀ i, (B i).Monic) → (∀ i, Squarefree (B i)) → (∑ i, (B i).natDegree)≤ J →
      (∀ i, (a i).Monic) → (∀ i, (M i).Monic) →
      (∀ i, IsCoprime (M i) (a i)) →
      (∀ i, ((a i).natDegree : ℝ) ≤ A*d) →
      (∀ i, ((M i).natDegree : ℝ) ≤ H*d) →
      (∀ i, (a i).natDegree ≠ d+(M i).natDegree) →
      (∀ i j, i ≠ j → derivativeCrossNumerator (a i) (M i) (a j) (M j) ≠ 0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d}, ∏ i, moebius (B i*(a i+f.val*M i))‖ ≤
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
  have hρstrict : ρ<1/(p : ℝ) := by rw [hρeq]; nlinarith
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
  refine ⟨δ, hδ, ?_⟩
  intro J
  obtain ⟨Cpr, hCpr, hpr⟩ := principal_derivative_label_bound (F := F)
    (H+(s.card : ℝ)*(A+3*H)+(J : ℝ)) γ (by positivity) hγ
  obtain ⟨d₀, hcut⟩ := exists_uniformOverlapCutoff_add_le hp0 hρ.le hρstrict J
  refine ⟨Cov*q+Cpr*q+q^J*C₀, by positivity, d₀, ?_⟩
  intro d hd₀ hd B a M hB hsB hJ ha hM hcop hadeg hMdeg hgap hcross
  let t := (d+p-1)/p
  let L := uniformOverlapCutoff p ρ d
  let N : ℝ := Nat.card (monicDerivativeSet F d)
  let Q₀ := ∏ ij ∈ s, derivativeCrossNumerator (a ij.1) (M ij.1) (a ij.2) (M ij.2)
  let Q := Q₀ * ∏ i, B i
  have hQ₀ : Q₀≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro ij hij
    exact hcross ij.1 ij.2 (Finset.mem_filter.mp hij).2
  have hPB : (∏ i, B i).Monic := monic_prod_of_monic _ _ (fun i _ => hB i)
  have hQ : Q ≠ 0 := mul_ne_zero hQ₀ hPB.ne_zero
  have hPBdeg : ((∏ i, B i).natDegree : ℝ) ≤ J := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => hB i)]
    exact_mod_cast hJ
  have hQdeg : ((M i₀).natDegree : ℝ)+Q.natDegree ≤
      (H+(s.card : ℝ)*(A+3*H)+(J : ℝ))*d := by
    have hcrossdeg := natDegree_prod_cross_le_real s a M d A H hadeg hMdeg
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hJd : (J : ℝ) ≤ (J : ℝ)*d := by nlinarith [show (0 : ℝ)≤(J : ℝ) from Nat.cast_nonneg J]
    change ((M i₀).natDegree : ℝ)+((Q₀ * ∏ i, B i).natDegree : ℝ) ≤ _
    rw [natDegree_mul hQ₀ hPB.ne_zero, Nat.cast_add]
    dsimp only [Q₀] at *
    nlinarith [hMdeg i₀]
  have hL : L+J≤ t := hcut d hd₀
  have hmod (v : monicDerivativeSet F d) :
      η*((∏ i, derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i) /
        gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i))
          (derivativeOverlapModulus s a M v.val)).natDegree : ℝ) ≤ t := by
    calc
      _ ≤ η*((Fintype.card ι : ℝ)*(max (1+2*H) (A+H))*d) := mul_le_mul_of_nonneg_left
        (natDegree_prod_residual_derivativeSupport_le_real_sharp a M _ d v A H hadeg hMdeg) hη.le
      _ ≤ (d : ℝ)/(p : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg d)
        calc _ = η*(Fintype.card ι : ℝ)*(max (1+2*H) (A+H)) * d := by ring
          _ ≤ 1/(p : ℝ) * d := h
          _ = _ := by ring
      _ ≤ (t : ℝ) := (ceil_div_cast_bounds hp0 d).1
  have hover := hov d L a M hd
    (fun ij hij => hcross ij.1 ij.2 (Finset.mem_filter.mp hij).2) hadeg hMdeg
  have hprin := hpr d (M i₀) Q (rationalDerivNumerator (a i₀) (M i₀)) (hM i₀) hQ hQdeg
  have henv := norm_tsum_monic_noncoprime_affine_le_fiber_envelope_of_decay hC₀.le hdecay hp hη.le
    i₀ s hs B a M hB hsB ha hM hcop d hd hgap L J hJ hL (fun v _ => hmod v)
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
  have hgnorm : N*(q^(L+J)*(C₀*q^((1-β)*(t : ℝ)))) =
      (q^J*C₀)*q^((d : ℝ)+(L : ℝ)-β*(t : ℝ)) := by
    rw [pow_add, ← Real.rpow_natCast q L,
      show (1-β)*(t : ℝ)=(t : ℝ)+(-β*(t : ℝ)) by ring, Real.rpow_add hq0]
    calc
      _ = (q^J*C₀)*(N*q^(t : ℝ))*(q^(L : ℝ)*q^(-β*(t : ℝ))) := by ring
      _ = _ := by
        rw [hcard, ← Real.rpow_add hq0, mul_assoc, ← Real.rpow_add hq0]
        congr 2
        ring
  apply hb.trans
  change (Cov*q^(γ*(d : ℝ))*N*q^(-(L : ℝ))+Cpr*q^((1/2+γ)*(d : ℝ)))*q^t +
    N*(q^(L+J)*(C₀*q^((1-β)*(t : ℝ)))) ≤ _
  rw [add_mul, hovnorm, hprnorm, hgnorm]
  exact hsave Cov Cpr (q^J*C₀) hCov.le hCpr.le (by positivity) d

/-- Original sharp API; the saving still precedes J. -/
theorem exists_uniform_noncoprime_affine_power_saving_sharp (hbound : QuadraticShortCharacterBound F)
    (hp : Odd p) (i₀ : ι) (A H : ℝ) (hA : 0≤ A) (hH : 0≤ H)
    {η β : ℝ} (hη : 0<η) (hη1 : η≤1) (hβ : 0<β) (hβhalf : β<1/2)
    (hscale : Real.exp 1/η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (hsize : η*(Fintype.card ι : ℝ)*(max (1+2*H) (A+H)) ≤ 1/(p : ℝ)) :
    ∃ δ : ℝ, 0<δ ∧ ∀ J : ℕ, ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ (d : ℕ), d₀≤ d → 0< d → ∀ (B a M : ι → F[X]),
      (∀ i, (B i).Monic) → (∀ i, Squarefree (B i)) → (∑ i, (B i).natDegree)≤ J →
      (∀ i, (a i).Monic) → (∀ i, (M i).Monic) →
      (∀ i, IsCoprime (M i) (a i)) →
      (∀ i, ((a i).natDegree : ℝ) ≤ A*d) →
      (∀ i, ((M i).natDegree : ℝ) ≤ H*d) →
      (∀ i, (a i).natDegree ≠ d+(M i).natDegree) →
      (∀ i j, i ≠ j → derivativeCrossNumerator (a i) (M i) (a j) (M j) ≠ 0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d}, ∏ i, moebius (B i*(a i+f.val*M i))‖ ≤
        C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  exact exists_uniform_noncoprime_affine_power_saving_sharp_of_decay (by positivity)
    (quadraticCharacterDecay_of_shortCharacterBound hbound hη hη1 hβhalf hscale)
    hp i₀ A H hA hH hη hβ hβhalf hsize

/-- Primitive input with the same numerical hypotheses and saving before J. -/
theorem exists_uniform_noncoprime_affine_power_saving_sharp_of_primitive {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hbound : PrimitiveQuadraticShortBound F A₀)
    (hp : Odd p) (i₀ : ι) (A H : ℝ) (hA : 0≤ A) (hH : 0≤ H)
    {η β : ℝ} (hη : 0<η) (hη1 : η≤1) (hβ : 0<β) (hβhalf : β<1/2)
    (hscale : Real.exp 1/η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (hsize : η*(Fintype.card ι : ℝ)*(max (1+2*H) (A+H)) ≤ 1/(p : ℝ)) :
    ∃ δ : ℝ, 0<δ ∧ ∀ J : ℕ, ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ (d : ℕ), d₀≤ d → 0< d → ∀ (B a M : ι → F[X]),
      (∀ i, (B i).Monic) → (∀ i, Squarefree (B i)) → (∑ i, (B i).natDegree)≤ J →
      (∀ i, (a i).Monic) → (∀ i, (M i).Monic) →
      (∀ i, IsCoprime (M i) (a i)) →
      (∀ i, ((a i).natDegree : ℝ) ≤ A*d) →
      (∀ i, ((M i).natDegree : ℝ) ≤ H*d) →
      (∀ i, (a i).natDegree ≠ d+(M i).natDegree) →
      (∀ i j, i ≠ j → derivativeCrossNumerator (a i) (M i) (a j) (M j) ≠ 0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d}, ∏ i, moebius (B i*(a i+f.val*M i))‖ ≤
        C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    intro h
    rw [h] at hp
    exact (by decide : ¬Odd (2 : ℕ)) hp
  obtain ⟨C₀,hC₀,hdecay⟩ := exists_quadraticCharacterDecay_of_primitive hA₀ hbound hF
    hη hη1 hβ hβhalf hscale
  exact exists_uniform_noncoprime_affine_power_saving_sharp_of_decay hC₀ hdecay hp i₀ A H hA hH
    hη (by positivity) (by linarith) hsize

/-- The sharp field-size threshold supplies a saving exponent before every fixed
common-factor degree bound. The constant and threshold may depend on that bound. -/
theorem exists_uniform_noncoprime_affine_power_saving_of_card_gt
    (hbound : QuadraticShortCharacterBound F) (hp : Odd p) (i₀ : ι)
    (A H : ℝ) (hA : 0≤ A) (hH : 0≤ H)
    (hq : ((p : ℝ)*(Fintype.card ι : ℝ)*Real.exp 1*max (1+2*H) (A+H))^2 < Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∀ J : ℕ, ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ (d : ℕ), d₀≤ d → 0< d → ∀ (B a M : ι → F[X]),
      (∀ i, (B i).Monic) → (∀ i, Squarefree (B i)) → (∑ i, (B i).natDegree)≤ J →
      (∀ i, (a i).Monic) → (∀ i, (M i).Monic) →
      (∀ i, IsCoprime (M i) (a i)) →
      (∀ i, ((a i).natDegree : ℝ) ≤ A*d) →
      (∀ i, ((M i).natDegree : ℝ) ≤ H*d) →
      (∀ i, (a i).natDegree ≠ d+(M i).natDegree) →
      (∀ i j, i ≠ j → derivativeCrossNumerator (a i) (M i) (a j) (M j) ≠ 0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d}, ∏ i, moebius (B i*(a i+f.val*M i))‖ ≤
        C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  let D : ℝ := max (1+2*H) (A+H)
  have hD : 1≤ D := by dsimp [D]; exact le_trans (by linarith) (le_max_left _ _)
  have hp2 : (2 : ℝ)≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ)< p := by linarith
  have hk : (1 : ℝ)≤ Fintype.card ι := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i₀⟩)
  have hpk : 1≤(p : ℝ)*(Fintype.card ι : ℝ) := by nlinarith
  have hC : 1≤(p : ℝ)*(Fintype.card ι : ℝ)*D := by nlinarith
  have hfield : ((p : ℝ)*(Fintype.card ι : ℝ)*D*Real.exp 1)^2 < Nat.card F := by
    convert hq using 1
    dsimp [D]
    ring
  obtain ⟨η,β,hη,hη1,hβ,hβhalf,hsize,hscale⟩ := exists_short_character_parameters hC hfield
  apply exists_uniform_noncoprime_affine_power_saving_sharp hbound hp i₀ A H hA hH hη hη1 hβ hβhalf hscale
  apply (le_div_iff₀ hp0).mpr
  change η*(Fintype.card ι : ℝ)*D*(p : ℝ)≤1
  nlinarith [hsize.le]

/-- Primitive input at the unchanged strict field-size threshold. -/
theorem exists_uniform_noncoprime_affine_power_saving_of_card_gt_of_primitive
    {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hbound : PrimitiveQuadraticShortBound F A₀) (hp : Odd p) (i₀ : ι)
    (A H : ℝ) (hA : 0≤ A) (hH : 0≤ H)
    (hq : ((p : ℝ)*(Fintype.card ι : ℝ)*Real.exp 1*max (1+2*H) (A+H))^2 < Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∀ J : ℕ, ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ (d : ℕ), d₀≤ d → 0< d → ∀ (B a M : ι → F[X]),
      (∀ i, (B i).Monic) → (∀ i, Squarefree (B i)) → (∑ i, (B i).natDegree)≤ J →
      (∀ i, (a i).Monic) → (∀ i, (M i).Monic) →
      (∀ i, IsCoprime (M i) (a i)) →
      (∀ i, ((a i).natDegree : ℝ) ≤ A*d) →
      (∀ i, ((M i).natDegree : ℝ) ≤ H*d) →
      (∀ i, (a i).natDegree ≠ d+(M i).natDegree) →
      (∀ i j, i ≠ j → derivativeCrossNumerator (a i) (M i) (a j) (M j) ≠ 0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d}, ∏ i, moebius (B i*(a i+f.val*M i))‖ ≤
        C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  let D : ℝ := max (1+2*H) (A+H)
  have hD : 1≤ D := by dsimp [D]; exact le_trans (by linarith) (le_max_left _ _)
  have hp2 : (2 : ℝ)≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ)< p := by linarith
  have hk : (1 : ℝ)≤ Fintype.card ι := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i₀⟩)
  have hpk : 1≤(p : ℝ)*(Fintype.card ι : ℝ) := by nlinarith
  have hC : 1≤(p : ℝ)*(Fintype.card ι : ℝ)*D := by nlinarith
  have hfield : ((p : ℝ)*(Fintype.card ι : ℝ)*D*Real.exp 1)^2 < Nat.card F := by
    convert hq using 1
    dsimp [D]
    ring
  obtain ⟨η,β,hη,hη1,hβ,hβhalf,hsize,hscale⟩ := exists_short_character_parameters hC hfield
  apply exists_uniform_noncoprime_affine_power_saving_sharp_of_primitive hA₀ hbound hp i₀ A H hA hH hη hη1 hβ hβhalf hscale
  apply (le_div_iff₀ hp0).mpr
  change η*(Fintype.card ι : ℝ)*D*(p : ℝ)≤1
  nlinarith [hsize.le]

end ChowlaAndTwinPrimeOverFqT
