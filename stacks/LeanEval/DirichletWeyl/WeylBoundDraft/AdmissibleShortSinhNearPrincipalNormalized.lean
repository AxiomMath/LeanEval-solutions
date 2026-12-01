module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearPrincipalRaw
public import LeanEval.DirichletWeyl.WeylBoundDraft.NearPrincipalPhysicalMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearPrincipalNormalized
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson AFEParameterDecay
open AdmissibleShortHGaussianNormalized AdmissibleShortSinhNearHSpectrum

lemma product_shift (L : Fin 4→ℝ) (hL : ∀i,0<L i) (ε : ℝ) :
    (∏i,L i^(1+ε))=(∏i,L i)*(∏i,L i)^ε := by
  simp_rw [Real.rpow_add (hL _),Real.rpow_one]
  rw [Finset.prod_mul_distrib,Real.finsetProd_rpow Finset.univ L (fun i _=>(hL i).le)]

/-- The complete original low principal packet, with only explicit small-radius losses.
Inactive actual low masks contribute exactly zero. No prime-field estimate is needed. -/
theorem exists_bound (ε : ℝ) (hε : 0<ε) : ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀ (T Δ R L : ℝ) (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs) (k : PhysicalProfileDyadic.Index 4),
      1≤Δ → Δ^2≤T → 0<R → R≤T → 0<L →
      T/(64*Real.pi)≤center q v.2 (PhysicalProfileDyadic.scales k) →
      ‖AnisotropicPrincipalProfile.error χ
        (verticalSpectrum (AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k) (fun _=>1+ε)) (fun _=>1+ε)‖≤
        C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*R*L^3*(AdmissibleShortSinhNearCubicScale.bound R L)^5*
          ((q:ℝ)*(∏i,PhysicalProfileDyadic.scales k i))^ε := by
  classical
  obtain ⟨C,hC,hb⟩ := AdmissibleShortSinhNearPrincipalRaw.exists_bound ε hε
  let D : ℝ := 512*(64*Real.pi)^3/(2*Real.pi)
  have hD : 0<D := by dsimp [D];positivity
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro q _ hq χ hχ T Δ R L M v e k hΔ hDT hR hRT hL hTX
  have hq0 : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hT : 1≤T := by nlinarith
  have hP : 0<∏i,PhysicalProfileDyadic.scales k i := Finset.prod_pos (fun i _=>PhysicalProfileDyadic.scales_pos k i)
  by_cases hm : ∀i,|AdmissibleShortSinhNearHProfile.normalizedFrequency q v.2 e (base (PhysicalProfileDyadic.scales k)) i|≤8*L
  · have ha := NearPrincipalPhysicalMass.mass χ hT (by linarith : 0≤Δ) hR hL v e
      (PhysicalProfileDyadic.scales k) (PhysicalProfileDyadic.scales_pos k) hTX hm
    have hh := hb hq χ hχ T Δ R L M v e k hΔ hDT hR hRT hL hTX
    apply hh.trans
    rw [product_shift _ (PhysicalProfileDyadic.scales_pos k),Real.mul_rpow hq0.le hP.le]
    calc
      _ = (C*(AdmissibleShortSinhNearCubicScale.bound R L)^5*((q:ℝ)^ε*(∏i,PhysicalProfileDyadic.scales k i)^ε))*
        (‖AdmissibleShortSinhNearHChart.amplitude χ T Δ R v (PhysicalProfileDyadic.scales k)‖*
          (∏i,PhysicalProfileDyadic.scales k i)*Real.sqrt (pair 1 T (DyadicRescale.firstScale q v.2)
            (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2))) := by ring
      _ ≤ (C*(AdmissibleShortSinhNearCubicScale.bound R L)^5*((q:ℝ)^ε*(∏i,PhysicalProfileDyadic.scales k i)^ε))*
        (D*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*R*L^3) :=
        mul_le_mul_of_nonneg_left ha (by have := (AdmissibleShortSinhNearCubicScale.bound_pos hR hL).le;positivity)
      _ = _ := by ring
  · push Not at hm
    have he (t : Space 4) : verticalSpectrum (AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k) (fun _=>1+ε) t=0 := by
      rw [spectrum_eq χ hΔ (by nlinarith) hR L M v e k (fun _=>1+ε) t,
        AdmissibleShortSinhNearLowMellin.carrier_zero χ T Δ R 1 hL M v e k hm,
        AdmissibleShortSinhNearLowMellin.carrier_zero χ T Δ R (-1) hL M v e k hm]
      simp only [CompactLogMellin.transform,Pi.zero_apply,mul_zero,integral_zero,add_zero]
    simp only [AnisotropicPrincipalProfile.error,he,zero_mul,integral_zero,mul_zero,norm_zero]
    have := (AdmissibleShortSinhNearCubicScale.bound_pos hR hL).le
    positivity

end DirichletWeylBound.AdmissibleShortSinhNearPrincipalNormalized
