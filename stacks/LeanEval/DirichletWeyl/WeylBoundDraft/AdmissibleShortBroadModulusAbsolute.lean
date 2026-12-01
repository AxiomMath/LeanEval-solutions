module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadModulusSmall
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrequencyCubeCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmallXPowerAbsorption

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortBroadModulusAbsolute
open Real Complex AdmissibleShortFiniteRestriction AdmissibleShortBroadModulusBoundary
open AdmissibleShortHFullFamily AdmissibleShortDyadicWindow DyadicTailModuli

def loss (M : ℕ) : ℝ := modulusOrder M+8+3*(frequencyExponent M:ℝ)
lemma loss_nonneg (M : ℕ) : 0≤loss M := by unfold loss modulusOrder;positivity

/-- Absolute mass on the actual broad modulus annulus, permitting an arbitrary bounded
frequency mask and retaining all zero strata. The constant precedes all original parameters. -/
theorem exists_polynomial_bound (δ B : ℝ) (hδ : 0<δ) (M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),
      64*Real.pi≤T → T^δ≤Δ → Δ^2≤T → 2≤(q:ℝ)*T →
      ∀(b : Bool)(ω : ℕ→DyadicTailSummation.Index→(Fin 3→ℤ)→ℂ),(∀r v m,‖ω r v m‖≤1) →
      (∑r∈moduli q ((q:ℝ)*T) (modulusOrder M+2),∑v∈good ((q:ℝ)*T),
        ∑m∈FrequencyLatticeTail.box (((q:ℝ)*T)^(frequencyExponent M:ℝ)),
          ‖ω r v m*((mask q T M r:ℂ)*coefficient q v*
            AdmissibleShortDyadicPoisson.term (r:=r+1) χ T Δ ((v.1+1:ℕ):ℝ) v.2 b m)‖)≤
              C*((q:ℝ)*T)^loss M*T^(-B) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortBroadModulusSmall.exists_term_bound δ B hδ
  obtain ⟨D,hD,hd⟩ := AdmissibleShortOuterMass.exists_weighted_bound 1 (by norm_num)
  refine ⟨27*C*D,by positivity,?_⟩
  intro q iq χ T Δ hT hΔ hDT hQ b ω hω
  have hQ0 : 0<(q:ℝ)*T := by linarith
  have hT0 : 0<T := lt_of_lt_of_le (by positivity : 0<64*Real.pi) hT
  have hfreq : ((FrequencyLatticeTail.box (((q:ℝ)*T)^(frequencyExponent M:ℝ))).card:ℝ)≤
      27*(((q:ℝ)*T)^(frequencyExponent M:ℝ))^3 :=
    FrequencyCubeCount.card (Real.one_le_rpow (by linarith) (Nat.cast_nonneg _))
  have hcoeff : (∑v∈good ((q:ℝ)*T),‖coefficient q v‖)≤D*((q:ℝ)*T) := by
    simpa only [Real.rpow_one] using hd q ((q:ℝ)*T) hQ
  calc
    _ ≤ ∑r∈moduli q ((q:ℝ)*T) (modulusOrder M+2),∑v∈good ((q:ℝ)*T),
        ∑_m∈FrequencyLatticeTail.box (((q:ℝ)*T)^(frequencyExponent M:ℝ)),
          ‖coefficient q v‖*(C*((q:ℝ)*T)^5*T^(-B)) := by
      apply Finset.sum_le_sum
      intro r hr
      apply Finset.sum_le_sum
      intro v hv
      apply Finset.sum_le_sum
      intro m hm
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hω r v m)).trans
        (hb q χ T Δ M hT hΔ hDT hQ b r v hv m)
    _ = ((moduli q ((q:ℝ)*T) (modulusOrder M+2)).card:ℝ)*
        ((FrequencyLatticeTail.box (((q:ℝ)*T)^(frequencyExponent M:ℝ))).card:ℝ)*
        (∑v∈good ((q:ℝ)*T),‖coefficient q v‖)*(C*((q:ℝ)*T)^5*T^(-B)) := by
      simp only [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,←Finset.sum_mul]
      ring
    _ ≤ ((q:ℝ)*T)^(modulusOrder M+2)*(27*(((q:ℝ)*T)^(frequencyExponent M:ℝ))^3)*
        (D*((q:ℝ)*T))*(C*((q:ℝ)*T)^5*T^(-B)) := by
      gcongr
      exact DyadicTailModuli.card_le q hQ0.le
    _ = _ := by
      have he : ((q:ℝ)*T)^(modulusOrder M+2)*(((q:ℝ)*T)^(frequencyExponent M:ℝ))^3*
          ((q:ℝ)*T)*((q:ℝ)*T)^5=((q:ℝ)*T)^loss M := by
        have h6 : ((q:ℝ)*T)*((q:ℝ)*T)^5=((q:ℝ)*T)^(6:ℝ) := by
          rw [Real.rpow_ofNat]
          ring
        calc
          _ = ((q:ℝ)*T)^(modulusOrder M+2)*(((q:ℝ)*T)^(frequencyExponent M:ℝ))^3*
              (((q:ℝ)*T)*((q:ℝ)*T)^5) := by ring
          _ = ((q:ℝ)*T)^(modulusOrder M+2)*(((q:ℝ)*T)^(frequencyExponent M:ℝ))^3*
              ((q:ℝ)*T)^(6:ℝ) := by rw [h6]
          _ = _ := by
            rw [←Real.rpow_natCast (((q:ℝ)*T)^(frequencyExponent M:ℝ)) 3,
              ←Real.rpow_mul hQ0.le,←Real.rpow_add hQ0,←Real.rpow_add hQ0]
            congr 1
            unfold loss
            norm_num
            ring
      calc
        _ = (27*C*D)*(((q:ℝ)*T)^(modulusOrder M+2)*(((q:ℝ)*T)^(frequencyExponent M:ℝ))^3*
          ((q:ℝ)*T)*((q:ℝ)*T)^5)*T^(-B) := by ring
        _ = _ := by rw [he]

/-- An arbitrary saving for the actual annulus, including its zero-coordinate correction. -/
theorem exists_bound (δ γ A : ℝ) (hδ : 0<δ) (hγ : 0<γ) (hA : 0≤A) (M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),
      64*Real.pi*(q:ℝ)^γ≤T → T^δ≤Δ → Δ^2≤T →
      ∀(b : Bool)(ω : ℕ→DyadicTailSummation.Index→(Fin 3→ℤ)→ℂ),(∀r v m,‖ω r v m‖≤1) →
      (∑r∈moduli q ((q:ℝ)*T) (modulusOrder M+2),∑v∈good ((q:ℝ)*T),
        ∑m∈FrequencyLatticeTail.box (((q:ℝ)*T)^(frequencyExponent M:ℝ)),
          ‖ω r v m*((mask q T M r:ℂ)*coefficient q v*
            AdmissibleShortDyadicPoisson.term (r:=r+1) χ T Δ ((v.1+1:ℕ):ℝ) v.2 b m)‖)≤
              C*((q:ℝ)*T)^(-A) := by
  obtain ⟨C,hC,hb⟩ := exists_polynomial_bound δ ((loss M+A)*(1+γ⁻¹)) hδ M
  refine ⟨C,hC,?_⟩
  intro q iq χ T Δ hT hΔ hDT b ω hω
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have ht := SmallXPowerAbsorption.threshold hq hγ.le (by nlinarith [Real.pi_gt_three] : 1≤64*Real.pi) hT
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hQ : 2≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  exact (hb q χ T Δ ht.1 hΔ hDT hQ b ω hω).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (SmallXPowerAbsorption.absorb (by linarith) hT1 hγ ht.2 (loss_nonneg M) hA) hC.le)

end DirichletWeylBound.AdmissibleShortBroadModulusAbsolute
