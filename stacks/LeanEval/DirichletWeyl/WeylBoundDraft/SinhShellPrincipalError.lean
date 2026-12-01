module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellPrincipalContourMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhPrincipalContourDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellPrincipalError
open ProductMellin AnisotropicHMellin ExponentialPhaseMellin SinhShellCoefficientMass

/-- The literal sinh principal contour remainder has arbitrary inverse-(Tr)
saving at a genuine proportional radius. Every physical scale and q factor is explicit. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(c ε : ℝ)
    (hc : 0<c)(hc2 : c<1/2)(hε : 0<ε){u₀ u₁ : ℝ}(hu : u₀<u₁) :
    ∃K : ℝ,1≤K ∧ ∀W : ℝ,0≤W → ∀M A j l m : ℕ,∃C : ℝ,0<C ∧
    ∀η : ℝ→ℂ,ContDiff ℝ ∞ η → Function.support η⊆Icc (Real.exp u₀) (Real.exp u₁) →
    ∀B : ℝ,0≤B → (∀k≤5,∀z∈Icc u₀ u₁,‖iteratedDeriv k (logAmplitude η) z‖≤B) →
    ∀(q : ℕ)[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀p : P,∀σ s T Δ b Y₁ Y₂ u r R U : ℝ,∀a : Fin 3→ℝ,
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 2*K≤T*r → 1≤U →
      ∀L : Fin 4→ℝ,(∀i,0<L i) → ∀ξ : ℝ,
      let E := coefficient F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a
      let G := PhysicalPrincipalAmplitude.amplitude q L ξ E
      ‖AnisotropicPrincipalShift.remainder χ L G (1-c) (1+c) (T*r/(2*K)) 1 (W*(T*r))‖≤
        C*(q:ℝ)^(c+ε)*CompactMellinScaleEnvelope.scale L (1-c) (1+c)*B*r*(Real.exp u)^(-3/2:ℝ)/
          (1+Δ*r/2)^M/Real.sqrt U/(T*r)^A := by
  obtain ⟨K,hK,hb⟩ := SinhShellPrincipalContourMass.exists_bound F c hc hc2 hu
  obtain ⟨D,hD,hd⟩ := AnisotropicPrincipalErrorData.exists_bound c ε hc hc2 hε
  refine ⟨K,hK,?_⟩
  intro W hW M A j l m
  obtain ⟨Ce,hCe,C,hC,hb⟩ := hb M (A+9) A j l m
  let E₀ := W*(1+W)^8*(2*K)^(A+9)+1
  have hE₀ : 0<E₀ := by dsimp [E₀];positivity
  refine ⟨D*C*E₀,by positivity,?_⟩
  intro η hη hsupp B hB hj q iq hq χ hχ p σ s T Δ b Y₁ Y₂ u r R U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU L hL ξ
  dsimp only
  have hK0 : 0<K := by linarith
  have hTr1 : 1≤T*r := by linarith
  have hTr0 : 0<T*r := by linarith
  have hZ : 1≤T*r/(2*K) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hsmall : 2*K*(T*r/(2*K))≤T*r := by
    rw [mul_div_cancel₀ _ (by positivity : 2*K≠0)]
  obtain ⟨hdata,hm⟩ := hb η hη hsupp B hB hj q hq χ hχ p σ s T Δ b Y₁ Y₂ u r R U a
    hσ hs hΔ hDT hbt hr hr1 hR hTr1 hU L hL ξ (T*r/(2*K)) (W*(T*r)) hZ (by positivity) hsmall
  have herr := hd q hq χ hχ L _ (T*r/(2*K)) 1 (W*(T*r)) _ _ hdata
  simp only [div_one] at herr
  have he := SinhPrincipalContourDecay.bound hK hTr hW A
  let P₀ := C*CompactMellinScaleEnvelope.scale L (1-c) (1+c)*B*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/Real.sqrt U
  have hP₀ : 0≤P₀ := by
    have hh := (CompactMellinScaleEnvelope.scale_pos L hL (1-c) (1+c)).le
    dsimp [P₀];positivity
  have hm' := hm.trans (mul_le_mul_of_nonneg_left he hP₀)
  exact herr.trans ((mul_le_mul_of_nonneg_left hm' (by positivity : 0≤D*(q:ℝ)^(c+ε))).trans_eq (by
    dsimp [E₀,P₀]
    simp only [div_eq_mul_inv]
    ac_rfl))

end DirichletWeylBound.SinhShellPrincipalError
