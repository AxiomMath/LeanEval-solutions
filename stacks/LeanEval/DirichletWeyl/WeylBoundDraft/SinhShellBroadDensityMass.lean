module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellDensitySupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.UniformDensityJetMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactParameterFrequencyMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadUniformLogProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellBroadDensityMass
open ProductMellin

/-- The actual broad logarithmic weight, including reciprocal-modulus and Mellin real-part factors. -/
def weighted {P : Type*}(F : UniformLogProfileFamily P)(p : P)(ρ : Fin 4→ℝ)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r R y : ℝ)(a : Fin 3→ℝ)(z : Space 4) : ℂ :=
  (UniformLogProfileOperations.mellinWeight F ρ).value p z*
    SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R y a z

lemma smooth {P : Type*}(F : UniformLogProfileFamily P)(p : P)(ρ : Fin 4→ℝ)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(σ : ℝ){s T Δ b : ℝ}
    (hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)
    (Y₁ Y₂ u R : ℝ){r : ℝ}(hr : 0<r)(a : Fin 3→ℝ) :
    ContDiff ℝ ∞ (fun x : Space 4×ℝ=>weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R x.2 a x.1) :=
  (((UniformLogProfileOperations.mellinWeight F ρ).smooth p).comp contDiff_fst).mul
    (SinhShellDensityFrequency.smooth χ j l m σ hs hΔ hDT hb Y₁ Y₂ u R hr a)

lemma support {P : Type*}(F : UniformLogProfileFamily P)(p : P)(ρ : Fin 4→ℝ)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r R y : ℝ)(a : Fin 3→ℝ) :
    tsupport (weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a)⊆F.supportSet :=
  tsupport_mul_subset_left.trans ((UniformLogProfileOperations.mellinWeight F ρ).support p)

/-- Actual frequency-integrated derivatives remain uniformly bounded after multiplication by the
original broad compact H family and exact logarithmic Mellin/prefactor weight. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ)(M N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R : ℝ)
      (a : Fin 3→ℝ)(z : Space 4),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 1≤T*r →
      Integrable (fun y : ℝ=>iteratedFDeriv ℝ N (weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z) ∧
      (∫y : ℝ,‖iteratedFDeriv ℝ N (weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z‖)≤
        C*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M*Real.sqrt (T*r) := by
  classical
  let W := UniformLogProfileOperations.mellinWeight F ρ
  choose C hC hb using fun k : Fin (N+1)=>SinhShellDensitySupport.exists_global_mass M k.val j l m
  let B := 1+∑k,C k
  have hB : 0<B := by
    have hh : 0≤∑k,C k := Finset.sum_nonneg (fun k _=>(hC k).le)
    dsimp [B];linarith only [hh]
  have hCB (k : Fin (N+1)) : C k≤B := by
    have hh := Finset.single_le_sum (fun i _=>(hC i).le) (Finset.mem_univ k)
    dsimp [B];linarith only [hh]
  obtain ⟨D,hD,hd⟩ := W.jets N
  let g : Space 4→ℝ := fun z=>(Real.exp (z 3)/2)^(-3/2:ℝ)
  have hg : Continuous g := ((Real.continuous_exp.comp (PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 3)).div_const 2).rpow_const
    (fun z=>Or.inl (by positivity : Real.exp (z 3)/2≠0))
  obtain ⟨E,hE⟩ := W.compact.exists_bound_of_continuousOn hg.continuousOn
  have hD0 : 0<D := by linarith only [hD]
  refine ⟨2^N*D*B*(|E|+1),by positivity,?_⟩
  intro p q χ σ s T Δ b Y₁ Y₂ u r R a z hσ hs hΔ hDT hbt hr hr1 hR hTr
  let G : Space 4×ℝ→ℂ := fun x=>SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R x.2 a x.1
  have hG := SinhShellDensityFrequency.smooth χ j l m σ hs hΔ
    (by nlinarith only [hΔ,hDT] : Δ≤T) hbt.le Y₁ Y₂ u R hr a
  by_cases hz : z∈W.supportSet
  · let A := B*(Real.exp (u+z 3)/2)^(-3/2:ℝ)/(1+Δ*r/2)^M*Real.sqrt (T*r)
    have hi (k : ℕ)(hk : k≤N) :
        Integrable (fun y : ℝ=>iteratedFDeriv ℝ k (fun x=>G (x,y)) z) ∧
        (∫y : ℝ,‖iteratedFDeriv ℝ k (fun x=>G (x,y)) z‖)≤A := by
      let i : Fin (N+1) := ⟨k,by omega⟩
      have hh := hb i χ σ s T Δ b Y₁ Y₂ u r R a z hσ hs hΔ hDT hbt hr hr1 hR hTr
      exact ⟨hh.1,hh.2.trans (by dsimp [A];gcongr;exact hCB i)⟩
    have h := UniformDensityJetMass.multiply hG (W.smooth p) N z
      (by dsimp [A];positivity : 0≤A) (by linarith only [hD] : 0≤D)
      (fun k hk=>hd p k hk z hz) (fun k hk=>(hi k hk).1) (fun k hk=>(hi k hk).2)
    refine ⟨h.1,h.2.trans ?_⟩
    have hgz : g z≤|E|+1 := by
      have hh := hE z hz
      exact (le_abs_self (g z)).trans ((by simpa only [Real.norm_eq_abs] using hh : |g z|≤E).trans (by linarith only [le_abs_self E]))
    have hscale : (Real.exp (u+z 3)/2)^(-3/2:ℝ)=(Real.exp u)^(-3/2:ℝ)*g z := by
      rw [Real.exp_add,show Real.exp u*Real.exp (z 3)/2=Real.exp u*(Real.exp (z 3)/2) by ring,
        Real.mul_rpow (Real.exp_pos _).le (by positivity)]
    dsimp only [A]
    rw [hscale]
    calc
      _ = (2^N*D*B*g z)*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M*Real.sqrt (T*r) := by ring
      _ ≤ _ := by gcongr
  · have he (y : ℝ) : iteratedFDeriv ℝ N (weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z=0 := by
      have hsupp : tsupport (weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a)⊆W.supportSet :=
        tsupport_mul_subset_left.trans (W.support p)
      by_contra hn
      exact hz (hsupp (support_iteratedFDeriv_subset N hn))
    simp_rw [he,norm_zero,integral_zero]
    exact ⟨integrable_zero _ _ _,by positivity⟩

/-- Genuine joint H-coordinate and frequency derivative mass of the actual broad weighted density. -/
theorem exists_joint_bound {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ)(M N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R : ℝ)
      (a : Fin 3→ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 1≤T*r →
      Integrable (fun x : Space 4×ℝ=>iteratedFDeriv ℝ N
        (weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R x.2 a) x.1) ∧
      (∫x : Space 4×ℝ,‖iteratedFDeriv ℝ N
        (weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R x.2 a) x.1‖)≤
        C*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M*Real.sqrt (T*r) := by
  obtain ⟨C,hC,hb⟩ := exists_bound F ρ M N j l m
  let V := (volume F.supportSet).toReal
  have hV : 0≤V := ENNReal.toReal_nonneg
  refine ⟨C*(V+1),by positivity,?_⟩
  intro p q χ σ s T Δ b Y₁ Y₂ u r R a hσ hs hΔ hDT hbt hr hr1 hR hTr
  let A := C*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M*Real.sqrt (T*r)
  have hA : 0≤A := by dsimp [A];positivity
  let D : Space 4×ℝ→(Space 4 [×N]→L[ℝ] ℂ) := fun x=>iteratedFDeriv ℝ N
    (weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R x.2 a) x.1
  have hD : Continuous D := (JointSmoothIntegral.contDiff_partial_jets
    (smooth F p ρ χ j l m σ hs hΔ (by nlinarith only [hΔ,hDT] : Δ≤T) hbt.le Y₁ Y₂ u R hr a) N).continuous
  have hzero (z : Space 4)(y : ℝ)(hz : z∉F.supportSet) : D (z,y)=0 := by
    by_contra hn
    exact hz (support F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a (support_iteratedFDeriv_subset N hn))
  have hrow (z : Space 4) := hb p χ σ s T Δ b Y₁ Y₂ u r R a z hσ hs hΔ hDT hbt hr hr1 hR hTr
  have h := CompactParameterFrequencyMass.bound volume hD F.compact hA hzero
    (fun z=>(hrow z).1) (fun z=>(hrow z).2)
  refine ⟨h.1,h.2.trans ?_⟩
  change V*A≤_
  calc
    _ ≤ (V+1)*A := mul_le_mul_of_nonneg_right (by linarith) hA
    _ = _ := by dsimp [A];ring

/-- The family used above is literally the original broad dyadic cutoff at the physical H point,
with the exact real-part Mellin weight and reciprocal-modulus square. -/
lemma actual_value (cutoffs : Fin 4→ℕ)(k : PhysicalProfileDyadic.Index 4)(ρ : Fin 4→ℝ)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r R y : ℝ)(a : Fin 3→ℝ)(z : Space 4) :
    weighted BroadUniformLogProfile.family (cutoffs,k) ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a z=
      (Real.exp (-∑i,ρ i*z i):ℂ)*
        ((PhysicalProfileDyadic.weight k (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z)*
          BroadFourCutoff.value cutoffs (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z):ℝ):ℂ)*
        (Real.exp (2*z 3):ℂ)*SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R y a z := by
  unfold weighted UniformLogProfileOperations.mellinWeight UniformLogProfileOperations.multiply
  dsimp only
  rw [BroadUniformLogProfile.value_eq]
  unfold UniformLogProfileOperations.multiplier
  ring

end DirichletWeylBound.SinhShellBroadDensityMass
