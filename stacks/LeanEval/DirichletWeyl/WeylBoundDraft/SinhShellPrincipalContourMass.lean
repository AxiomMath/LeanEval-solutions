module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellPrincipalContourEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellPrincipalSmallMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellPrincipalContourMass
open ProductMellin AnisotropicHMellin ExponentialPhaseMellin SinhShellCoefficientMass

/-- Actual principal error Data and mass for the original sinh coefficient. The
horizontal/exterior term and genuine small-y term are both explicitly bounded. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(c : ℝ)(hc : 0<c)(hc2 : c<1/2)
    {u₀ u₁ : ℝ}(hu : u₀<u₁) :
    ∃K : ℝ,1≤K ∧ ∀M N A j l m : ℕ,∃Ce : ℝ,0<Ce ∧ ∃C : ℝ,0<C ∧
    ∀η : ℝ→ℂ,ContDiff ℝ ∞ η → Function.support η⊆Icc (Real.exp u₀) (Real.exp u₁) →
    ∀B : ℝ,0≤B → (∀k≤5,∀z∈Icc u₀ u₁,‖iteratedDeriv k (logAmplitude η) z‖≤B) →
    ∀(q : ℕ)[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀p : P,∀σ s T Δ b Y₁ Y₂ u r R U : ℝ,∀a : Fin 3→ℝ,
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 1≤T*r → 1≤U →
      ∀L : Fin 4→ℝ,(∀i,0<L i) → ∀ξ Z Y : ℝ,1≤Z → 0≤Y → 2*K*Z≤T*r →
      let E := coefficient F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a
      let G := PhysicalPrincipalAmplitude.amplitude q L ξ E
      let D := Ce*B*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/Real.sqrt U/Real.sqrt (T*r)
      let H := PrincipalContourRadial.horizontal L c Z D N
      AnisotropicPrincipalErrorData.Data χ L G c Z 1 Y H H ∧
      (∫y in Icc (-Y) Y,AnisotropicPrincipalErrorIntegral.mass L G c Z H H y)≤
        C*CompactMellinScaleEnvelope.scale L (1-c) (1+c)*B*r*(Real.exp u)^(-3/2:ℝ)/
          (1+Δ*r/2)^M/Real.sqrt U*(Y*(1+Y)^8/Real.sqrt (T*r)/Z^N+1/(T*r)^A) := by
  obtain ⟨K,hK,hs⟩ := SinhShellPrincipalSmallMass.exists_bound F c hc.le hu
  refine ⟨K,hK,?_⟩
  intro M N A j l m
  obtain ⟨Ce,hCe,he⟩ := SinhShellPrincipalContourEnvelope.exists_bound F c hu M N j l m
  obtain ⟨Cs,hCs,hs⟩ := hs M A j l m
  let D₀ := 8*(2+(|1-c|+|1+c|))^8*Ce*
    (4*c+2*PrincipalContourRadial.oneMass/c^4)*PrincipalContourRadial.threeMass
  have hD₀ : 0≤D₀ := by
    have h1 := PrincipalContourRadial.oneMass_nonneg
    have h3 := PrincipalContourRadial.threeMass_nonneg
    dsimp [D₀];positivity
  let C := 1+D₀+Cs/c^4
  have hC : 0<C := by dsimp [C];positivity
  have hDC : D₀≤C := by
    dsimp [C]
    have h : 0≤Cs/c^4 := by positivity
    linarith
  have hsC : Cs/c^4≤C := by dsimp [C];linarith
  refine ⟨Ce,hCe,C,hC,?_⟩
  intro η hη hsupp B hB hj q iq hq χ hχ p σ s T Δ b Y₁ Y₂ u r R U a hσ hs' hΔ hDT hbt hr hr1 hR hTr hU L hL ξ Z Y hZ hY hsmall
  dsimp only
  let E := coefficient F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a
  let G := PhysicalPrincipalAmplitude.amplitude q L ξ E
  let D := Ce*B*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/Real.sqrt U/Real.sqrt (T*r)
  have hD : 0≤D := by dsimp [D];positivity
  obtain ⟨hF,hhol,hb⟩ := he η hη hsupp B hB hj p χ σ s T Δ b Y₁ Y₂ u r R U a hσ hs' hΔ hDT hbt hr hr1 hR hTr hU L hL ξ
  have hdata := PrincipalContourData.data hq χ hχ L hL G c Z D Y N hc hc2 hZ hD hY hF hhol hb
  have hmass := (PrincipalContourMass.integral_bound L hL G c Z D Y N hc hZ hD hY hF hb).2
  have hlow := (hs η hη hsupp B hB hj p χ σ s T Δ b Y₁ Y₂ u r R U a hσ hs' hΔ hDT hbt hr hr1 hR hTr hU L hL ξ Z hsmall).2
  let W := CompactMellinScaleEnvelope.scale L (1-c) (1+c)*B*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/Real.sqrt U
  let big := Y*(1+Y)^8/Real.sqrt (T*r)/Z^N
  let low := 1/(T*r)^A
  have hW : 0≤W := by
    have h := (CompactMellinScaleEnvelope.scale_pos L hL (1-c) (1+c)).le
    dsimp [W];positivity
  have hbig : 0≤big := by dsimp [big];positivity
  have hlow0 : 0≤low := by dsimp [low];positivity
  have hlarge : 8*Y*PrincipalContourEdges.coefficient L c Z D N Y*PrincipalContourRadial.threeMass=D₀*(W*big) := by
    unfold PrincipalContourEdges.coefficient CoordinatePrincipalRadial.coefficient
    rw [abs_of_nonneg hY]
    dsimp [D,D₀,W,big]
    simp only [div_eq_mul_inv]
    ac_rfl
  have hsmall' : (∫y in Icc (-(2*Z)) (2*Z),PrincipalContourMass.smallSlice L G c y)/c^4≤(Cs/c^4)*(W*low) :=
    (div_le_div_of_nonneg_right hlow (by positivity : 0≤c^4)).trans_eq (by dsimp [W,low];simp only [div_eq_mul_inv,one_mul];ac_rfl)
  refine ⟨hdata,?_⟩
  calc
    _ ≤ 8*Y*PrincipalContourEdges.coefficient L c Z D N Y*PrincipalContourRadial.threeMass+
        (∫y in Icc (-(2*Z)) (2*Z),PrincipalContourMass.smallSlice L G c y)/c^4 := hmass
    _ ≤ D₀*(W*big)+(Cs/c^4)*(W*low) := by rw [hlarge];exact add_le_add le_rfl hsmall'
    _ ≤ C*(W*big)+C*(W*low) := add_le_add (mul_le_mul_of_nonneg_right hDC (mul_nonneg hW hbig))
      (mul_le_mul_of_nonneg_right hsC (mul_nonneg hW hlow0))
    _ = _ := by dsimp [W,big,low];simp only [mul_add,div_eq_mul_inv,one_mul];ac_rfl

end DirichletWeylBound.SinhShellPrincipalContourMass
