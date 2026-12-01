module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierParabolicCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierShapeMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierParabolicCentralMass
open Complex Real Set MeasureTheory
open scoped ContDiff
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseRemainder CarrierParabolicCutoff

/-- The actual full central profile, including v=0, has sharp original spatial saving and a
fixed tenth-power transition cost. The physical outer cutoff and both carrier signs remain. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ)
    {A : Set (Fin 3→ℝ)}(hA : IsCompact A)(j l m : ℕ)
    {ψ : ℝ→ℂ}(hψ : ContDiff ℝ ∞ ψ)(hψs : Function.support ψ⊆Icc (-1:ℝ) 1)
    {β D : ℝ}(hβ : 0≤β)(hD : 0<D) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀ {q : ℕ}(χ : DirichletCharacter ℂ q)(σ T Δ b u r₁ r₂ x : ℝ)(a : Fin 3→ℝ),
    0<T → σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T → |x|≤β*Real.exp u →
    (∀z∈tsupport (F.value p),0≤u+z 3 ∧ scaled a z∈A) →
    let κ := central ψ (D*CarrierParabolicScale.radius T (Real.exp u))
    Integrable (fun t : Space=>(1+‖ProductMellin.verticalLine ρ t‖)^4*
      ‖CompactLogMellin.transform (original χ j l m (F.value p) κ σ T Δ b u r₁ r₂ x a)
        (ProductMellin.verticalLine ρ t)‖) ∧
    (∫t : Space,(1+‖ProductMellin.verticalLine ρ t‖)^4*
      ‖CompactLogMellin.transform (original χ j l m (F.value p) κ σ T Δ b u r₁ r₂ x a)
        (ProductMellin.verticalLine ρ t)‖)≤C*(Real.exp u)^(-3/2:ℝ)/T*(1+T^2/Real.exp u)^10 := by
  have hψc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hψs
  obtain ⟨L₀,hLb⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  obtain ⟨L,hL,hL₀⟩ : ∃ L : ℝ, 0≤L ∧ L₀≤L := ⟨max L₀ 0,le_max_right _ _,le_max_left _ _⟩
  have hb (v : ℝ) : ‖ψ v‖≤L+1 := by
    have h := hLb v
    linarith
  obtain ⟨C,hC,hc⟩ := CarrierShapeMass.exists_bound F ρ hA j l m
  let I : ℝ := ∫v : ℝ,‖CarrierDyadicPartition.cutoff v‖
  have hI : 0≤I := integral_nonneg (fun _=>norm_nonneg _)
  let B : ℝ := 8*β*D^2*Real.cosh 1^2
  have hB : 0≤B := by dsimp [B];positivity
  refine ⟨2*C*(1+B)^9*(L+1)*D*(I+1),by positivity,?_⟩
  intro p q χ σ T Δ b u r₁ r₂ x a hT hσ hΔ hDT hbt hx hpar
  let U := T^2/Real.exp u
  have hU : 0≤U := by dsimp [U];positivity
  have hRp := CarrierParabolicScale.positive hT (Real.exp_pos u)
  obtain ⟨hi,hm⟩ := hc p _ (smooth hψ _) (compact hψc _) χ σ T Δ b u r₁ r₂ x a
    (B*(1+U)) (by positivity) (fun v hv=>shape hψs hT (Real.exp_pos u) hβ hD hx hv)
    hσ hΔ hDT hbt hpar
  refine ⟨hi,hm.trans ?_⟩
  have hmass := mass hψ hψc (mul_pos hD hRp) (by positivity : 0≤L+1) hb
  have hlen := CarrierParabolicScale.length hT (Real.exp_pos u)
  have hpol : 1+B*(1+U)≤(1+B)*(1+U) := by nlinarith
  calc
    _ ≤ C*((1+B)*(1+U))^9*(Real.exp u)^(-3/2:ℝ)*
      ((L+1)*(D*CarrierParabolicScale.radius T (Real.exp u))*I) := by gcongr
    _ ≤ C*((1+B)*(1+U))^9*(Real.exp u)^(-3/2:ℝ)*
      ((L+1)*(D*(2*(1+U)/T))*(I+1)) := by gcongr; linarith
    _ = _ := by rw [mul_pow];dsimp only [U];ring

end DirichletWeylBound.CarrierParabolicCentralMass
