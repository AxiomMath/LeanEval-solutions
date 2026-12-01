module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadHModulus

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real
namespace DirichletWeylBound.AdmissibleShortBroadHModulusBound
open HOctantPoisson GlobalHSeries AdmissibleShortDyadicWindow AdmissibleShortFiniteRestriction
open AdmissibleShortHFullFamily AdmissibleShortBroadHModulus

def term {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)
    (r : ℕ)(v : DyadicTailSummation.Index) : ℂ :=
  (AdmissibleShortBroadModulusBoundary.mask q T M r:ℂ)*coefficient q v*
    ∑m∈FrequencyLatticeTail.box (((q:ℝ)*T)^(frequencyExponent M:ℝ)),
      nonzeroSelector m*AdmissibleShortDyadicPoisson.term (r:=r+1) χ T Δ ((v.1+1:ℕ):ℝ) v.2 b m

lemma summable_term {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(hT : 1≤T)(hQ : 2≤(q:ℝ)*T) : Summable (fun r=>term χ b T Δ M r v) := by
  apply summable_of_ne_finset_zero (s:=DyadicTailModuli.moduli q ((q:ℝ)*T) (modulusOrder M+2))
  intro r hr
  have hz : AdmissibleShortBroadModulusBoundary.mask q T M r=0 := by
    by_contra hn
    exact hr (AdmissibleShortBroadModulusBoundary.support hT hQ hn)
  simp only [term,hz,Complex.ofReal_zero,zero_mul]

lemma sum_series_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ : ℝ)(M : ℕ)(hT : 1≤T)(hQ : 2≤(q:ℝ)*T) :
    (∑v∈good ((q:ℝ)*T),∑e : Signs,∑'z : Index,
      HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
        (AdmissibleShortBroadHBoundary.modulus χ b T Δ M v e) z)=
      ∑'r : ℕ,∑v∈good ((q:ℝ)*T),∑m∈FrequencyLatticeTail.box (((q:ℝ)*T)^(frequencyExponent M:ℝ)),
        nonzeroSelector m*((AdmissibleShortBroadModulusBoundary.mask q T M r:ℂ)*coefficient q v*
          AdmissibleShortDyadicPoisson.term (r:=r+1) χ T Δ ((v.1+1:ℕ):ℝ) v.2 b m) := by
  simp_rw [AdmissibleShortBroadHModulus.sum_series_tsum χ hχ b T Δ M _ (by linarith : 0≤(q:ℝ)*T)]
  change (∑v∈good ((q:ℝ)*T),∑'r : ℕ,term χ b T Δ M r v)=_
  rw [←Summable.tsum_finsetSum (fun v _=>summable_term χ b T Δ M v hT hQ)]
  apply tsum_congr
  intro r
  apply Finset.sum_congr rfl
  intro v _
  simp only [term,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- Actual original H modulus boundary has arbitrary saving in the genuine high-height range.
The full-cube nonzero selector is explicit, so zero strata are never discarded implicitly. -/
theorem exists_bound (δ γ A : ℝ)(hδ : 0<δ)(hγ : 0<γ)(hA : 0≤A)(M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive→∀T Δ : ℝ,
      64*Real.pi*(q:ℝ)^γ≤T → T^δ≤Δ → Δ^2≤T → ∀b : Bool,
      ‖∑v∈good ((q:ℝ)*T),∑e : Signs,∑'z : Index,
        HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
          (AdmissibleShortBroadHBoundary.modulus χ b T Δ M v e) z‖≤C*((q:ℝ)*T)^(-A) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortBroadModulusZero.exists_masked_bound δ γ A hδ hγ hA M
  refine ⟨C,hC,?_⟩
  intro q _ χ hχ T Δ hT hΔ hDT b
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have ht := SmallXPowerAbsorption.threshold hq hγ.le (by nlinarith [Real.pi_gt_three] : 1≤64*Real.pi) hT
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hQ : 2≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  rw [sum_series_eq χ hχ b T Δ M hT1 hQ]
  exact hb q χ T Δ hT hΔ hDT b (fun _r _v m=>nonzeroSelector m) (fun _r _v m=>norm_nonzeroSelector m)
end DirichletWeylBound.AdmissibleShortBroadHModulusBound
