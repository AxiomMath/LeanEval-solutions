module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierShellJointIBP
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierShellIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierHighShell
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshResidualShapeBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierHighShellJoint
open Complex Real Set MeasureTheory
open scoped ContDiff
open AdmissibleShortTransverseGeometry GaussianTransverseChart GaussianTransverseJointChart

/-- A high original shell has summable logarithmic jets with only a fixed honest Delta loss. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P){A : Set (Fin 3→ℝ)}(hA : IsCompact A)
    {ψ κ : ℝ→ℂ}(hψ : ContDiff ℝ ∞ ψ)(hψc : HasCompactSupport ψ)(hκ : ContDiff ℝ ∞ κ)
    (hκs : Function.support κ⊆Icc (-2:ℝ) 2)(hκi : ∀v∈tsupport κ,1/2≤|v|)
    {α β γ : ℝ}(hα : 0<α)(_hβ : 0<β)(hγ : 0≤γ)(k j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀a₀ : P,∀ {q : ℕ}(χ : DirichletCharacter ℂ q),
    ∀r X σ s T Δ b u r₁ r₂ x : ℝ,∀a : Fin 3→ℝ,
    0<r → r≤1/2 → 0<X → 1≤X*r^2 → σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → |x|≤γ*X →
    4*T≤(CarrierSlopeBounds.lower α/2)*(X*r) →
    (∀z∈tsupport (F.value a₀),0≤u+z 3 ∧ scaled a z∈A) →
    (∀z∈F.supportSet,α*X≤x*CubicPhaseMellin.ratio (ProductMellin.expPoint z) ∧
      x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)≤β*X) → ∀z∈F.supportSet,
    ‖iteratedFDeriv ℝ k (CarrierTransverseIntegralJets.integrated χ j l m (F.value a₀)
      (fun v=>ψ v*κ (v/r)) σ s T Δ b u r₁ r₂ x a) z‖≤
      C*Δ^(2*k+2)*(Real.exp u)^(-3/2:ℝ)*r/(X*r^2)^2 := by
  let L := CarrierSlopeBounds.lower α/2
  have hL : 0<L := by dsimp [L];have := CarrierSlopeBounds.lower_pos hα;positivity
  let B := 4*Real.pi*γ/L+1
  let A₀ := 1+4*γ*(Real.cosh 1)^2
  have hA₀ : 0<A₀ := by dsimp [A₀];positivity
  obtain ⟨C,hC,hb⟩ := CarrierShellJointIBP.exists_bound F hA hψ hκ hκs (k+2) k j l m B
  refine ⟨C*A₀^k/L^(k+2),by positivity,?_⟩
  intro a₀ q χ r X σ s T Δ b u r₁ r₂ x a hr hrh hX hXR hσ hs hΔ hDT hbt hx hhigh hpar hξ z hz
  have hH : 0<L*(X*r) := by positivity
  have hσabs : |σ|=1 := by rcases sq_eq_one_iff.mp hσ with h|h <;> simp [h]
  have hcoef : |4*Real.pi*σ*x*r/(L*(X*r))|≤B := by
    have he : 4*Real.pi*σ*x*r/(L*(X*r))=(4*Real.pi/L)*σ*(x/X) := by field_simp
    rw [he,abs_mul,abs_mul,abs_of_pos (by positivity : 0<4*Real.pi/L),hσabs,mul_one,abs_div,abs_of_pos hX]
    have hh : |x|/X≤γ := (div_le_iff₀ hX).mpr hx
    dsimp [B]
    calc
      _ ≤ (4*Real.pi/L)*γ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by
        have he : (4*Real.pi/L)*γ=4*Real.pi*γ/L := by ring
        rw [he]
        linarith
  have hconst : |-2*b/(L*(X*r))|≤B := by
    rw [abs_div,abs_mul,abs_of_pos hH,hbt]
    norm_num
    have hh : 2*T/(L*(X*r))≤1 := (div_le_one hH).mpr (by change 4*T≤L*(X*r) at hhigh;linarith)
    dsimp [B]
    have hp : 0≤4*Real.pi*γ/L := by positivity
    linarith
  let W := 4*γ*(Real.cosh 1)^2*(X*r^2)
  have hW : 0≤W := by dsimp [W];positivity
  have hshape (v : ℝ)(hv : v∈Icc (-2:ℝ) 2) : |x| *CoshResidualPhase.shape (r*v)≤W := by
    have hvabs := abs_le.mpr hv
    have hv1 : |r*v|≤1 := by rw [abs_mul,abs_of_pos hr];nlinarith [abs_nonneg v]
    have hsq : (r*v)^2≤4*r^2 := by nlinarith [sq_abs v,mul_self_le_mul_self (abs_nonneg v) hvabs,sq_nonneg r]
    calc
      _ ≤ (γ*X)*((Real.cosh 1)^2*(r*v)^2) := mul_le_mul hx (CoshResidualShapeBounds.quadratic hv1).2
        (CoshResidualPhase.shape_nonneg _) (by positivity)
      _ ≤ (γ*X)*((Real.cosh 1)^2*(4*r^2)) := by gcongr
      _ = W := by dsimp [W];ring
  have hgap (z : Space)(hz : z∈F.supportSet)(v : ℝ)(hv : v∈tsupport κ) :
      (L*(X*r))/2≤|CarrierResidualPhase.slope σ (x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)) b (r*v)| := by
    have hvh := closure_minimal hκs isClosed_Icc hv
    apply CarrierHighShell.slope hα hX (hξ z hz).1 (hξ z hz).2 hσ hbt hr hrh _ hhigh
    simpa only [mul_div_cancel_left₀ _ hr.ne'] using And.intro (hκi v hv) (abs_le.mpr hvh)
  have hh := hb a₀ χ r (L*(X*r)) σ s T Δ b u r₁ r₂ x W a hr (by linarith) hH hσ hs hΔ hDT hbt
    hcoef hconst hW hshape hpar hgap z hz
  let f : Space→ℂ := fun z=>∫v : ℝ,Complex.exp (I*(CarrierJointPhase.phase σ x b r (z,v):ℂ))*
    CarrierShellJointAmplitude.amplitude χ j l m (F.value a₀) ψ κ r σ s T Δ b u r₁ r₂ a (z,v)
  have hsmooth := CarrierTransverseIntegralJets.contDiff_integrated χ j l m (F.smooth a₀)
    (hψ.mul (hκ.comp (by fun_prop : ContDiff ℝ ∞ (fun v : ℝ=>v/r)))) (hψc.mul_right) hs hΔ (by nlinarith) hbt.le σ u r₁ r₂ x a
  have he : CarrierTransverseIntegralJets.integrated χ j l m (F.value a₀) (fun v=>ψ v*κ (v/r)) σ s T Δ b u r₁ r₂ x a=
      fun z=>(r:ℂ)*f z := funext (CarrierShellIdentity.integrated χ j l m (F.value a₀) ψ κ hr σ s T Δ b u r₁ r₂ x a)
  have hf : ContDiff ℝ ∞ f := by
    have hi : f=fun z=>(r:ℂ)⁻¹*CarrierTransverseIntegralJets.integrated χ j l m (F.value a₀) (fun v=>ψ v*κ (v/r)) σ s T Δ b u r₁ r₂ x a z := by
      funext z
      rw [he]
      simp only [←mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'),one_mul]
    rw [hi]
    exact contDiff_const.mul hsmooth
  rw [he]
  change ‖iteratedFDeriv ℝ k (fun z=>(r:ℂ) • f z) z‖≤_
  rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp)),norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  apply (mul_le_mul_of_nonneg_left hh hr.le).trans
  have hW1 : 1+W≤A₀*(X*r^2) := by dsimp [W,A₀];nlinarith
  have hbound := pow_le_pow_left₀ (by positivity : 0≤1+W) hW1 k
  calc
    _ ≤ r*(C*Δ^(k+2+k)*(Real.exp u)^(-3/2:ℝ)*(A₀*(X*r^2))^k/(L*(X*r)*r)^(k+2)) := by gcongr
    _ = _ := by
      rw [show k+2+k=2*k+2 by omega,mul_pow]
      have heL : L*(X*r)*r=L*(X*r^2) := by ring
      rw [heL,mul_pow,pow_add]
      field_simp
      ring

end DirichletWeylBound.CarrierHighShellJoint
