module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HeightFrequencyPhysical
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualPlusDyadicBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualLowRangePartition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualAllRangeBound
open Complex Real HOctantPoisson
open NonoscillatoryDyadicAssembly (Index primal dual modulus)
open ActualLowRangePartition

/-- The original AFE volume/modulus hypotheses, with no omitted frequency or Bessel-argument range. -/
def admissible (q T η : ℝ) (v : Index) : Prop :=
  q/2≤modulus v ∧ NormalizedMinusEstimate.volumeScale (primal v)≤q^3*T^3*q^η

/-- All original nonzero-frequency plus/minus physical bands are controlled, above a conductor
threshold fixed before physical parameters. Finite-field cancellation remains explicit. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    {L ε : ℝ} (hL : 0≤L) (hε : 0<ε) :
    ∃ η Q₀ K : ℝ,0<η ∧ η≤1 ∧ 1≤Q₀ ∧ 0<K ∧
      ∀ (q : ℕ) [NeZero q],2≤q → q.IsCubeFree' → Q₀≤q →
      ∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀ T d : ℝ,1≤T → T≤q → 0<d →
      ∀ S : Finset Index,(∀ v∈S,∀ i,(2:ℝ)^(v i)≤(q:ℝ)^L) →
      (∀ v∈S,admissible q T η v) →
      ‖ActualPlusPhysicalSum.original χ T d S‖+‖ActualMinusPhysicalSum.original χ T d S‖≤K*T^38*(q:ℝ)^ε := by
  obtain ⟨ηl,Kl,hηl,hηl1,hKl,hl⟩ := HeightFrequencyPhysical.exists_sum_bound hA hprime hL hε
  obtain ⟨κ,Q₀,hκ,hκη,hQ₀,hthreshold⟩ := PhysicalRangeThreshold.exists_parameters hηl
  obtain ⟨ηp,Kp,hηp,hηp1,hKp,hp⟩ := ActualPlusDyadicBound.exists_bound hA hprime hL hκ hε
  obtain ⟨E,hE,he⟩ := exists_plus_approximation (B := 1) hL hκ
  obtain ⟨F,hF,hf⟩ := ActualMinusRangePartition.exists_approximation (B := 1) hL hκ
  let η := min ηl ηp
  refine ⟨η,Q₀,E+F+Kp+2*Kl,lt_min hηl hηp,(min_le_left _ _).trans hηl1,hQ₀,by positivity,?_⟩
  intro q _ hq2 hq hqQ χ hχ T d hT hTq hd S hscale hadm
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hq0 : (0:ℝ)<q := zero_lt_one.trans_le hq1
  have ht : 0≤T := zero_le_one.trans hT
  have hpow := hthreshold q hqQ
  have hvol (v : Index) (hv : v∈S) {η' : ℝ} (hη' : η≤η') :
      NormalizedMinusEstimate.volumeScale (primal v)≤(q:ℝ)^3*T^3*(q:ℝ)^η' :=
    (hadm v hv).2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hη') (by positivity))
  have hlarge : ‖ActualPlusPhysicalSum.original χ T d (plusLarge q T κ S)‖≤Kp*T^4*(q:ℝ)^ε := by
    apply hp q hq2 hq χ hχ T d hT hTq hd _
      (fun v hv => hscale v (mem_plusLarge.mp hv).1)
    · intro v hv
      have hm := mem_plusLarge.mp hv
      refine ⟨(hadm v hm.1).1,?_,hvol v hm.1 (min_le_right _ _)⟩
      have hz : T^2≤2*T^2*(q:ℝ)^κ := by
        have := mul_le_mul_of_nonneg_left hpow (sq_nonneg T)
        nlinarith
      exact hz.trans hm.2
    · intro v hv
      exact LargePhaseBands.spectral_of_center v (mem_plusLarge.mp hv).2
  have hlowP : ‖ActualPlusPhysicalSum.original χ T d (plusLow q T κ S)‖≤Kl*T^38*(q:ℝ)^ε := by
    have hh := hl q hq2 hq χ hχ T d hT hTq hd (plusLow q T κ S)
      (fun v hv => hscale v (plusLow_subset _ _ _ _ hv))
      (fun v hv => ⟨plusLow_admissible hq1 hT hκ.le hκη hpow hv,
        (hadm v (plusLow_subset _ _ _ _ hv)).1,
        hvol v (plusLow_subset _ _ _ _ hv) (min_le_left _ _)⟩)
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans hh
  have hlowM : ‖ActualMinusPhysicalSum.original χ T d (ActualMinusRangePartition.low q T κ S)‖≤Kl*T^38*(q:ℝ)^ε := by
    have hh := hl q hq2 hq χ hχ T d hT hTq hd (ActualMinusRangePartition.low q T κ S)
      (fun v hv => hscale v (minusLow_subset _ _ _ _ hv))
      (fun v hv => ⟨minusLow_admissible hq1 hT hκ.le hκη hpow hv,
        (hadm v (minusLow_subset _ _ _ _ hv)).1,
        hvol v (minusLow_subset _ _ _ _ hv) (min_le_left _ _)⟩)
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hh
  have hplus : ‖ActualPlusPhysicalSum.original χ T d S‖≤
      E*(q:ℝ)^(-(1:ℝ))+Kp*T^4*(q:ℝ)^ε+Kl*T^38*(q:ℝ)^ε := by
    have hr := he q hq2 χ hχ T d hT hTq hd S hscale
    calc
      _ ≤ ‖ActualPlusPhysicalSum.original χ T d S-
          (ActualPlusPhysicalSum.original χ T d (plusLarge q T κ S)+ActualPlusPhysicalSum.original χ T d (plusLow q T κ S))‖+
          ‖ActualPlusPhysicalSum.original χ T d (plusLarge q T κ S)+ActualPlusPhysicalSum.original χ T d (plusLow q T κ S)‖ := norm_le_norm_sub_add _ _
      _ ≤ E*(q:ℝ)^(-(1:ℝ))+(Kp*T^4*(q:ℝ)^ε+Kl*T^38*(q:ℝ)^ε) :=
        add_le_add hr ((norm_add_le _ _).trans (add_le_add hlarge hlowP))
      _ = _ := by ring
  have hminus : ‖ActualMinusPhysicalSum.original χ T d S‖≤
      F*(q:ℝ)^(-(1:ℝ))+Kl*T^38*(q:ℝ)^ε := by
    exact (norm_le_norm_sub_add _ _).trans (add_le_add (hf q hq2 χ hχ T d hT hTq hd S hscale).2 hlowM)
  have hs : (q:ℝ)^(-(1:ℝ))≤T^38*(q:ℝ)^ε := by
    calc
      _ ≤ (q:ℝ)^ε := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hT)
  have ht4 : T^4≤T^38 := pow_le_pow_right₀ hT (by norm_num)
  calc
    _ ≤ (E*(q:ℝ)^(-(1:ℝ))+Kp*T^4*(q:ℝ)^ε+Kl*T^38*(q:ℝ)^ε)+
        (F*(q:ℝ)^(-(1:ℝ))+Kl*T^38*(q:ℝ)^ε) := add_le_add hplus hminus
    _ ≤ (E*(T^38*(q:ℝ)^ε)+Kp*T^38*(q:ℝ)^ε+Kl*T^38*(q:ℝ)^ε)+
        (F*(T^38*(q:ℝ)^ε)+Kl*T^38*(q:ℝ)^ε) := by gcongr
    _ = _ := by ring

end DirichletWeylBound.ActualAllRangeBound
