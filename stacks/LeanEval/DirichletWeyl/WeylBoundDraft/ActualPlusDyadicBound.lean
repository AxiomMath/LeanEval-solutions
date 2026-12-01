module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralSpatialLatticePartition
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralStationaryDyadicAssembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralPhysicalSum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualPlusDyadicBound
open Complex Real Set HOctantPoisson
open NonoscillatoryDyadicAssembly (Index primal dual modulus)

/-- The full original normalized-plus physical sum, with every finite correction and all three
true errors. Spectral order is chosen first; spatial order is chosen afterward. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    {L κ ε : ℝ} (hL : 0≤L) (hκ : 0<κ) (hε : 0<ε) :
    ∃ η K : ℝ, 0<η ∧ η≤1 ∧ 0<K ∧
      ∀ (q : ℕ) [NeZero q], 2≤q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1≤T → T≤q → 0<d →
      ∀ S : Finset Index, (∀ v∈S, ∀ i, (2:ℝ)^(v i)≤(q:ℝ)^L) →
      (∀ v∈S, SpectralStationaryDyadicAssembly.admissible q T η v) →
      (∀ v∈S, SpectralPhysicalSum.largeOscillation q T κ v) →
      ‖ActualPlusPhysicalSum.original χ T d S‖≤K*T^4*(q:ℝ)^ε := by
  obtain ⟨R,E,hE,he⟩ := SpectralPhysicalSum.exists_conductor_saving (B := 1) hL hκ
  obtain ⟨P,F,hF,_hP,hf⟩ := SpectralSpatialLatticePartition.exists_approximation R (B := 1) hL hκ
  obtain ⟨η,K,hη,hη1,hK,hmain⟩ := SpectralStationaryDyadicAssembly.exists_sum_bound hA hprime R P hL hε
  refine ⟨η,E+F+K,hη,hη1,by positivity,?_⟩
  intro q _ hq2 hq χ hχ T d hT hTq hd S hscale hadm hX
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hm : ‖SpectralSpatialLatticePartition.main R P χ T d S‖≤K*T^4*(q:ℝ)^ε :=
    (hmain q hq2 hq χ hχ T d hT hd S hscale hadm).2
  have hr : ‖ActualPlusPhysicalSum.original χ T d S-ActualPlusPhysicalSum.main R χ T d S‖≤E*(q:ℝ)^(-(1:ℝ)) := by
    rw [ActualPlusPhysicalSum.decomposition R χ hT hd,add_sub_cancel_left]
    exact (he q hq2 χ hχ T d hT hTq hd S hscale hX).2
  have hs := hf q hq2 χ hχ T d hT hTq hd S hscale hX
  have hsave : (q:ℝ)^(-(1:ℝ))≤T^4*(q:ℝ)^ε := by
    calc
      _ ≤ (q:ℝ)^ε := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hT)
  calc
    _ = ‖(ActualPlusPhysicalSum.original χ T d S-ActualPlusPhysicalSum.main R χ T d S)+
        (ActualPlusPhysicalSum.main R χ T d S-SpectralSpatialLatticePartition.main R P χ T d S)+
        SpectralSpatialLatticePartition.main R P χ T d S‖ := by congr 1;ring
    _ ≤ ‖ActualPlusPhysicalSum.original χ T d S-ActualPlusPhysicalSum.main R χ T d S‖+
        ‖ActualPlusPhysicalSum.main R χ T d S-SpectralSpatialLatticePartition.main R P χ T d S‖+
        ‖SpectralSpatialLatticePartition.main R P χ T d S‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ E*(q:ℝ)^(-(1:ℝ))+F*(q:ℝ)^(-(1:ℝ))+K*T^4*(q:ℝ)^ε := add_le_add (add_le_add hr hs) hm
    _ ≤ E*(T^4*(q:ℝ)^ε)+F*(T^4*(q:ℝ)^ε)+K*T^4*(q:ℝ)^ε :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsave hE.le)
        (mul_le_mul_of_nonneg_left hsave hF.le)) le_rfl
    _ = _ := by ring

end DirichletWeylBound.ActualPlusDyadicBound
