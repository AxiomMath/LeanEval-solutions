module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadModulusAbsolute

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortBroadModulusZero
open Real Complex AdmissibleShortFiniteRestriction AdmissibleShortBroadModulusBoundary
open AdmissibleShortHFullFamily AdmissibleShortDyadicWindow DyadicTailModuli HOctantPoisson

/-- The actual all-positive-moduli original Fourier expression with any bounded mask. -/
theorem exists_masked_bound (δ γ A : ℝ) (hδ : 0<δ) (hγ : 0<γ) (hA : 0≤A) (M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),
      64*Real.pi*(q:ℝ)^γ≤T → T^δ≤Δ → Δ^2≤T →
      ∀(b : Bool)(ω : ℕ→DyadicTailSummation.Index→(Fin 3→ℤ)→ℂ),(∀r v m,‖ω r v m‖≤1) →
      ‖∑'r : ℕ,∑v∈good ((q:ℝ)*T),∑m∈FrequencyLatticeTail.box (((q:ℝ)*T)^(frequencyExponent M:ℝ)),
          ω r v m*((mask q T M r:ℂ)*coefficient q v*
            AdmissibleShortDyadicPoisson.term (r:=r+1) χ T Δ ((v.1+1:ℕ):ℝ) v.2 b m)‖≤
              C*((q:ℝ)*T)^(-A) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortBroadModulusAbsolute.exists_bound δ γ A hδ hγ hA M
  refine ⟨C,hC,?_⟩
  intro q iq χ T Δ hT hΔ hDT b ω hω
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have ht := SmallXPowerAbsorption.threshold hq hγ.le (by nlinarith [Real.pi_gt_three] : 1≤64*Real.pi) hT
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hQ : 2≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  rw [tsum_eq_sum (s:=moduli q ((q:ℝ)*T) (modulusOrder M+2))]
  · apply (norm_sum_le _ _).trans
    apply le_trans _ (hb q χ T Δ hT hΔ hDT b ω hω)
    apply Finset.sum_le_sum
    intro r hr
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v hv=>norm_sum_le _ _))
  · intro r hr
    have hz : mask q T M r=0 := by
      by_contra h
      exact hr (AdmissibleShortBroadModulusBoundary.support hT1 hQ h)
    simp only [hz,Complex.ofReal_zero,zero_mul,mul_zero,Finset.sum_const_zero]

/-- Literal zero selector: the origin and all coordinate-plane overlaps occur once. -/
def zeroSelector (m : Frequency) : ℂ := if ∀i,m i≠0 then 0 else 1

lemma norm_zeroSelector_le (m : Frequency) : ‖zeroSelector m‖≤1 := by
  unfold zeroSelector
  split_ifs <;> simp

lemma zeroPart_factor (f : Frequency→ℂ) (m : Frequency) : zeroPart f m=zeroSelector m*f m := by
  unfold zeroPart zeroSelector
  split_ifs <;> simp

/-- Exact original zero-coordinate residual of the broad modulus annulus. -/
def value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ) (M : ℕ) : ℂ :=
  ∑'r : ℕ,(mask q T M r:ℂ)*∑v∈good ((q:ℝ)*T),coefficient q v*
    ∑m∈FrequencyLatticeTail.box (((q:ℝ)*T)^(frequencyExponent M:ℝ)),
      zeroPart (AdmissibleShortDyadicPoisson.term (r:=r+1) χ T Δ ((v.1+1:ℕ):ℝ) v.2 b) m

lemma value_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ) (M : ℕ) :
    value χ b T Δ M=
      ∑'r : ℕ,∑v∈good ((q:ℝ)*T),∑m∈FrequencyLatticeTail.box (((q:ℝ)*T)^(frequencyExponent M:ℝ)),
        zeroSelector m*((mask q T M r:ℂ)*coefficient q v*
          AdmissibleShortDyadicPoisson.term (r:=r+1) χ T Δ ((v.1+1:ℕ):ℝ) v.2 b m) := by
  unfold value
  apply tsum_congr
  intro r
  simp only [zeroPart_factor,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro m hm
  ring

/-- The zero-frequency subtraction required to pass from the full cube to H octants
has an arbitrary saving in the actual high-height range. No projected estimate is assumed. -/
theorem exists_bound (δ γ A : ℝ) (hδ : 0<δ) (hγ : 0<γ) (hA : 0≤A) (M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),
      64*Real.pi*(q:ℝ)^γ≤T → T^δ≤Δ → Δ^2≤T →
        ∀b : Bool,‖value χ b T Δ M‖≤C*((q:ℝ)*T)^(-A) := by
  obtain ⟨C,hC,hb⟩ := exists_masked_bound δ γ A hδ hγ hA M
  refine ⟨C,hC,?_⟩
  intro q iq χ T Δ hT hΔ hDT b
  rw [value_eq]
  exact hb q χ T Δ hT hΔ hDT b (fun _ _ m=>zeroSelector m) (fun _ _ m=>norm_zeroSelector_le m)

end DirichletWeylBound.AdmissibleShortBroadModulusZero
