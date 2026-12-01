module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ScaledWeightedHBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryModulusProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryWideNormalization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.StationaryWideJetLoss
open Complex Real MeasureTheory Set ProductMellin RescaledFourierProfile
open scoped ContDiff

/-- A genuine finite-jet bound supplies the correctly modulus-weighted full H contribution. -/
theorem exists_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (L : ℝ) (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ η K : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ w : (ZMod q)ˣ,
      ∀ (T C H : ℝ) (M : Fin 3 → ℝ),
      1 ≤ T → 0 < H → (q:ℝ)/2 ≤ C → C ≤ (q:ℝ)^L →
      (∀ i, 1 ≤ M i) → (∀ i, M i ≤ (q:ℝ)^L) →
      C ≤ H → (∏ i, M i) ≤ 4096*H → H ≤ (q:ℝ)^2*T^2*(q:ℝ)^η →
      ∀ (F : FourSpace → ℂ), ContDiff ℝ ∞ F → Function.support F ⊆ FourierProfileGeometry.box →
      ∀ J : ℝ, 0 ≤ J →
      (∀ j ≤ 13, ∀ z ∈ FourierProfileGeometry.box, ‖iteratedFDeriv ℝ j F z‖ ≤ J*(C^2*T^2/H)) →
      ‖∑' v : GlobalHSeries.Index, HSeriesMellin.weightedTerm χ w
        (MellinScaling.dilate (physicalScales q M C) (StationaryModulusProfile.weight F)) v‖/((q:ℝ)*C^2) ≤
        K*J*T^4*(q:ℝ)^ε := by
  obtain ⟨c,δ,η,ρ,hc,hc1,hδ,hδ1,hη,hη1,hρ,hρ1,hbp,hbn⟩ := StationaryHParameters.exists_parameters hL hε
  let E : Set (Fin 4 → ℝ) := Icc (fun _ => 1-c) (fun _ => 1) ∪ {fun _ => 1/2+δ}
  have hE : IsCompact E := isCompact_Icc.union isCompact_singleton
  obtain ⟨D,hD,hd⟩ := StationaryModulusProfile.exists_vertical_bound hE 13
  obtain ⟨B,hB,hb⟩ := ScaledWeightedHBound.exists_bound hA hprime (1/2+δ) c ρ (by linarith) hc hc1 hρ hρ1
  refine ⟨η,4160*B*D,hη,hη1,by positivity,?_⟩
  intro q _ hq2 hq χ hχ w T C H M hT hH hClo hCQ hM hMQ hCH hPH hHup F hF hs J hJ hj
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq0 : (0:ℝ) < q := by linarith
  have hC : 0 < C := by linarith
  have hMp : ∀ i, 0 < M i := fun i => lt_of_lt_of_le (by norm_num) (hM i)
  have hP : 0 < ∏ i, M i := Finset.prod_pos (fun i _ => hMp i)
  have hU : 0 ≤ C^2*T^2/H := by positivity
  have hprod : (∏ i, M i) ≤ ((q:ℝ)^L)^3 := by
    calc
      _ ≤ ∏ _i : Fin 3, (q:ℝ)^L := Finset.prod_le_prod₀ (fun i _ => (hMp i).le) (fun i _ => hMQ i)
      _ = _ := by simp
  have hSup : C*(∏ i, M i)/(q:ℝ) ≤ (q:ℝ)^(4*L) := by
    calc
      _ ≤ C*(∏ i, M i) := div_le_self (by positivity) hq1
      _ ≤ (q:ℝ)^L*((q:ℝ)^L)^3 := mul_le_mul hCQ hprod hP.le (by positivity)
      _ = ((q:ℝ)^L)^4 := by ring
      _ = _ := by rw [← Real.rpow_mul_natCast hq0.le]; congr 1; push_cast; ring
  have hnum := StationaryWideNormalization.bound hq1 hH hC hP hT hδ.le hCH hPH hHup hSup hbp hbn
  have hraw := hb q hq χ hχ w C M hClo hM (StationaryModulusProfile.weight F)
    (StationaryModulusProfile.contDiff_weight hF) (StationaryModulusProfile.support_weight hs)
    (D*(J*(C^2*T^2/H))) (by positivity) (hd F hF hs _ (mul_nonneg hJ hU) hj)
  calc
    _ ≤ (B*(D*(J*(C^2*T^2/H)))*
        ((C*(∏ i, M i)/(q:ℝ))*(q:ℝ)^(c+ρ)+
          (C*(∏ i, M i)/(q:ℝ))^(1/2+δ)*(q:ℝ)^(3/2+ρ)))/((q:ℝ)*C^2) :=
      div_le_div_of_nonneg_right hraw (by positivity)
    _ = (B*D*J)*((C^2*T^2/H)*
        ((C*(∏ i, M i)/(q:ℝ))*(q:ℝ)^(c+ρ)+
          (C*(∏ i, M i)/(q:ℝ))^(1/2+δ)*(q:ℝ)^(3/2+ρ))/((q:ℝ)*C^2)) := by ring
    _ ≤ (B*D*J)*(4160*T^4*(q:ℝ)^ε) := mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = _ := by ring

end DirichletWeylBound.StationaryWideJetLoss
