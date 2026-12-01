module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhHZero
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellPhysicalDual

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.AdmissibleShortSinhHDual
open ProductMellin HOctantPoisson DyadicRescale AdmissibleShortHGaussianNormalized
open AdmissibleShortSinhHChart AdmissibleShortSinhHProfile AdmissibleShortSinhHSpectrum

/-- The literal original MINUS H shell has an absolutely convergent nonprincipal integral,
with its actual arithmetic amplitude, both T carriers and all octants retained. -/
theorem exists_bound {A : ℝ}(hA : 2≤A)(hprime : PrimeFieldCharacterSumBound A)
    (c ε : ℝ)(hc : 1/2<c)(hε : 0<ε)(hε1 : ε≤1)
    (ρ : Fin 4→ℝ)(hρ : ∀i,c≤ρ i)(N : ℕ) :
    ∃C R₀ : ℝ,0<C ∧ 4≤R₀ ∧ ∀{q : ℕ}[NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀w : (ZMod q)ˣ,
      ∀T Δ σ r R : ℝ,∀M : ℕ,∀v : DyadicTailSummation.Index,∀e : Signs,
      ∀k : PhysicalProfileDyadic.Index 4,
      σ^2=1 → 1≤Δ → Δ^2≤T → 0<r → r≤1/2 → R₀≤R →
      T/(64*Real.pi)≤center q v.2 (PhysicalProfileDyadic.scales k) →
      center q v.2 (PhysicalProfileDyadic.scales k)≤16*T →
      Integrable (fun t : Space 4=>verticalSpectrum (profile χ T Δ R r M v e k σ) ρ t*
        SignedHDual.nonprincipal χ w (verticalLine ρ t)) ∧
      ‖AnisotropicProfileError.error χ w (verticalSpectrum (profile χ T Δ R r M v e k σ) ρ) ρ‖≤
        ‖amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
          (C*r*(Real.exp (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)*r)))^(-3/2:ℝ)/
            (1+Δ*r/2)^N*(T*r)^ε*(∏i,PhysicalProfileDyadic.scales k i^(ρ i))*(q:ℝ)^(3/2+ε)) := by
  obtain ⟨K,C,R₀,hK,hC,hR₀,hd⟩ := SinhShellPhysicalDual.exists_bound hA hprime c ε hc hε hε1
    BroadUniformLogProfile.family ρ hρ N 0 0 0
  refine ⟨2*C,R₀,by positivity,hR₀,?_⟩
  intro q _ hq χ hχ w T Δ σ r R M v e k hσ hΔ hDT hr hr1 hR hXlo hXhi
  let L := PhysicalProfileDyadic.scales k
  let X := center q v.2 L
  let x := phaseScale q v.2 e L σ
  let u := Real.log (X*r)
  let S := fun b : ℝ=>fun t : Space 4=>MellinScaling.factor L (verticalLine ρ t)*
    CompactLogMellin.transform (carrier χ T Δ R r b M v e k σ) (verticalLine ρ t)
  have hL := PhysicalProfileDyadic.scales_pos k
  have hX : 0<X := center_pos q v.2 L hL
  have hT : 0<T := by nlinarith only [hΔ,hDT]
  have hΔT : Δ≤T := by nlinarith only [hΔ,hDT]
  have hRpos : 0<R := by linarith only [hR₀,hR]
  have hrep (t : Space 4) : verticalSpectrum (profile χ T Δ R r M v e k σ) ρ t=
      amplitude χ T Δ v L*(S T t+S (-T) t) :=
    spectrum_eq χ hΔ hΔT hσ hr hRpos M v e k ρ t
  by_cases hx : 0<x
  · have hxscale : x=X*r^3*(shellParameters σ v.2 e L r 0*shellParameters σ v.2 e L r 1*
        shellParameters σ v.2 e L r 2) := AdmissibleShortSinhHZero.phaseScale_eq q v.2 e L σ hr
    have hUscale : x=(x/r^2)*r^2 := by field_simp
    have hb (b : ℝ)(hbt : |b|=T) :
        Integrable (fun t : Space 4=>S b t*SignedHDual.nonprincipal χ w (verticalLine ρ t)) ∧
        ‖AnisotropicProfileError.error χ w (S b) ρ‖≤
          C*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^N*(T*r)^ε*(∏i,L i^(ρ i))*(q:ℝ)^(3/2+ε) := by
      have h := hd (AdmissibleShortHFullFamily.cutoffs q T M,k) hq χ hχ w L hL σ (-1) T Δ b
        (firstScale q v.2) (secondScale q ((v.1+1:ℕ):ℝ) v.2) u r R X x (x/r^2)
        (shellParameters σ v.2 e L r) hσ (by norm_num) hΔ hDT hbt hr hr1 hR hX hXlo hXhi
        (Real.exp_log (mul_pos hX hr)) hx hxscale hUscale
      exact h.2
    obtain ⟨hi₁,hb₁⟩ := hb T (abs_of_pos hT)
    obtain ⟨hi₂,hb₂⟩ := hb (-T) (by rw [abs_neg,abs_of_pos hT])
    have hm (t : Space 4) : verticalSpectrum (profile χ T Δ R r M v e k σ) ρ t*
        SignedHDual.nonprincipal χ w (verticalLine ρ t)=amplitude χ T Δ v L*
        (S T t*SignedHDual.nonprincipal χ w (verticalLine ρ t)+
          S (-T) t*SignedHDual.nonprincipal χ w (verticalLine ρ t)) := by rw [hrep];ring
    refine ⟨?_,?_⟩
    · simp_rw [hm]
      exact (hi₁.add hi₂).const_mul _
    · have he : AnisotropicProfileError.error χ w (verticalSpectrum (profile χ T Δ R r M v e k σ) ρ) ρ=
          amplitude χ T Δ v L*(AnisotropicProfileError.error χ w (S T) ρ+
            AnisotropicProfileError.error χ w (S (-T)) ρ) := by
        unfold AnisotropicProfileError.error
        simp_rw [hm]
        rw [integral_const_mul,integral_add hi₁ hi₂]
        ring
      rw [he,norm_mul]
      apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans
      apply (mul_le_mul_of_nonneg_left (add_le_add hb₁ hb₂) (norm_nonneg _)).trans_eq
      dsimp only [u,X,L]
      ring
  · have hs (b : ℝ)(t : Space 4) : S b t=0 := by
      dsimp only [S]
      unfold CompactLogMellin.transform
      simp only [AdmissibleShortSinhHZero.carrier_zero χ T Δ b hr hr1 hRpos M v e k σ (le_of_not_gt hx),
        mul_zero,integral_zero]
    have hz (t : Space 4) : verticalSpectrum (profile χ T Δ R r M v e k σ) ρ t=0 := by
      rw [hrep,hs,hs,add_zero,mul_zero]
    simp only [hz,zero_mul,AnisotropicProfileError.error,integral_zero,mul_zero,norm_zero]
    refine ⟨integrable_zero _ _ _,?_⟩
    have hprod : 0≤∏i,PhysicalProfileDyadic.scales k i^(ρ i) :=
      Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (hL i).le _)
    positivity

end DirichletWeylBound.AdmissibleShortSinhHDual
