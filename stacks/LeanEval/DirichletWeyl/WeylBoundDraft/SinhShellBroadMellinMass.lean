module

public import LeanEval.DirichletWeyl.WeylBoundDraft.JointFourierJetMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellBroadDensityMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactLogMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.SinhShellBroadMellinMass
open ProductMellin

/-- Literal logarithmic Mellin integral of the original broad weighted shell density. -/
def mellin {P : Type*}(F : UniformLogProfileFamily P)(p : P)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r R : ℝ)(a : Fin 3→ℝ)(v : Fin 4→ℂ)(y : ℝ) : ℂ :=
  CompactLogMellin.transform (fun z=>F.value p z*(Real.exp (2*z 3):ℂ)*
    SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R y a z) v

lemma mellin_eq_fourier {P : Type*}(F : UniformLogProfileFamily P)(p : P)(ρ : Fin 4→ℝ)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r R : ℝ)(a : Fin 3→ℝ)(t : Space 4)(y : ℝ) :
    mellin F p χ j l m σ s T Δ b Y₁ Y₂ u r R a (verticalLine ρ t) y=
      JointFourierJetMass.transform (fun x : Space 4×ℝ=>
        SinhShellBroadDensityMass.weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R x.2 a x.1) t y := by
  unfold mellin JointFourierJetMass.transform
  rw [CompactLogMellin.transform_verticalLine]
  apply congrArg (fun f : Space 4→ℂ=>𝓕 f ((2*Real.pi)⁻¹ • t))
  funext z
  unfold CompactLogMellin.weighted SinhShellBroadDensityMass.weighted
    UniformLogProfileOperations.mellinWeight UniformLogProfileOperations.multiply
  dsimp only
  unfold UniformLogProfileOperations.multiplier
  change (Real.exp (-∑i,ρ i*z i):ℂ)*(F.value p z*(Real.exp (2*z 3):ℂ)*_)=_
  ring

/-- Actual degree-four weighted joint Mellin mass of the original broad shell density.
The constant precedes all family indices, conductors and original parameters. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ)(M j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R : ℝ)
      (a : Fin 3→ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 1≤T*r →
      Integrable (fun x : Space 4×ℝ=>(1+‖verticalLine ρ x.1‖)^4*
        ‖mellin F p χ j l m σ s T Δ b Y₁ Y₂ u r R a (verticalLine ρ x.1) x.2‖) ∧
      (∫x : Space 4×ℝ,(1+‖verticalLine ρ x.1‖)^4*
        ‖mellin F p χ j l m σ s T Δ b Y₁ Y₂ u r R a (verticalLine ρ x.1) x.2‖)≤
        C*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M*Real.sqrt (T*r) := by
  classical
  choose C hC hb using fun k : Fin 10=>SinhShellBroadDensityMass.exists_joint_bound F ρ M k.val j l m
  let B := 1+∑k,C k
  have hB : 0<B := by
    have hh : 0≤∑k,C k := Finset.sum_nonneg (fun k _=>(hC k).le)
    dsimp [B];linarith only [hh]
  have hCB (k : Fin 10) : C k≤B := by
    have hh := Finset.single_le_sum (fun i _=>(hC i).le) (Finset.mem_univ k)
    dsimp [B];linarith only [hh]
  obtain ⟨D,hD,hd⟩ := JointFourierJetMass.exists_bound ρ
  refine ⟨D*B,by positivity,?_⟩
  intro p q χ σ s T Δ b Y₁ Y₂ u r R a hσ hs hΔ hDT hbt hr hr1 hR hTr
  let G : Space 4×ℝ→ℂ := fun x=>SinhShellBroadDensityMass.weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R x.2 a x.1
  let A := B*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M*Real.sqrt (T*r)
  have hG : ContDiff ℝ ∞ G := SinhShellBroadDensityMass.smooth F p ρ χ j l m σ hs hΔ
    (by nlinarith only [hΔ,hDT] : Δ≤T) hbt.le Y₁ Y₂ u R hr a
  have hzero (z : Space 4)(y : ℝ)(hz : z∉F.supportSet) : G (z,y)=0 := by
    change SinhShellBroadDensityMass.weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a z=0
    apply image_eq_zero_of_notMem_tsupport
    exact fun hn=>hz (SinhShellBroadDensityMass.support F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a hn)
  have hj (k : ℕ)(hk : k≤9) :
      Integrable (fun x : Space 4×ℝ=>iteratedFDeriv ℝ k (fun z=>G (z,x.2)) x.1) ∧
      (∫x : Space 4×ℝ,‖iteratedFDeriv ℝ k (fun z=>G (z,x.2)) x.1‖)≤A := by
    let i : Fin 10 := ⟨k,by omega⟩
    have h := hb i p χ σ s T Δ b Y₁ Y₂ u r R a hσ hs hΔ hDT hbt hr hr1 hR hTr
    exact ⟨h.1,h.2.trans (by dsimp [A];gcongr;exact hCB i)⟩
  have h := hd G hG F.supportSet F.compact hzero A (by dsimp [A];positivity)
    (fun k hk=>(hj k hk).1) (fun k hk=>(hj k hk).2)
  simp_rw [mellin_eq_fourier]
  exact ⟨h.1,h.2.trans_eq (by dsimp [A];ring)⟩

end DirichletWeylBound.SinhShellBroadMellinMass
