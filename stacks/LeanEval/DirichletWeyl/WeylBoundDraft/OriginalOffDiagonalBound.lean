module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPhysicalBridge
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalDyadicScaleBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalOffDiagonalBound
open Complex Real PhysicalDyadicIndices

/-- Only actual primal volume and modulus conditions; there is no Fourier cutoff hypothesis. -/
def admissible (q T η : ℝ) (p : Base) : Prop :=
  q/2≤(2:ℝ)^p.2 ∧
  NormalizedMinusEstimate.volumeScale p.1≤q^3*T^3*q^η ∧
  DyadicPoisson.scales p.1 1*DyadicPoisson.scales p.1 2≤q^2*T^2*(q^η)^2

/-- Genuine original spatial Poisson/c finite outer sum is bounded; all Fourier frequencies
have been included through a proved approximation. Finite-field cancellation stays explicit. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    {L ε : ℝ} (hL : 0≤L) (hε : 0<ε) :
    ∃η Q₀ K : ℝ,0<η ∧ η≤1 ∧ 1≤Q₀ ∧ 0<K ∧
      ∀(q : ℕ) [NeZero q],2≤q → q.IsCubeFree' → Q₀≤q →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T : ℝ,1≤T → T≤q →
      ∀D : ℕ,(D:ℝ)≤(q:ℝ)^L → ∀S : ℕ → Finset Base,
      (∀d∈Finset.Icc 1 D,∀p∈S d,∀i,(2:ℝ)^(zeroEncode p i)≤(q:ℝ)^L) →
      (∀d∈Finset.Icc 1 D,d.Coprime q → ∀p∈S d,admissible q T η p) →
      ‖FiniteOriginalPoisson.original χ T D (fun d => zeros (S d))‖≤K*T^38*(q:ℝ)^ε := by
  obtain ⟨M,R,hR,happrox⟩ := FiniteOriginalPoisson.exists_approximation hL (by norm_num : (0:ℝ)<1)
  let L' := max L (M+2:ℕ)
  have hL' : 0≤L' := hL.trans (le_max_left _ _)
  obtain ⟨η,Q₀,K,hη,hη1,hQ₀,hK,hphysical⟩ := TruncatedFullOffDiagonal.exists_bound hA hprime hL' hε
  refine ⟨η,Q₀,R+K,hη,hη1,hQ₀,by positivity,?_⟩
  intro q _ hq hqc hqQ χ hχ T hT hTq D hD S hS hadm
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hq0 : (0:ℝ)<q := by positivity
  obtain ⟨N,hN,he⟩ := happrox q hq
  have hpow : (q:ℝ)^L≤(q:ℝ)^L' := Real.rpow_le_rpow_of_exponent_le hq1 (le_max_left _ _)
  have hfreq : (2:ℝ)^N≤(q:ℝ)^L' := hN.trans
    (Real.rpow_le_rpow_of_exponent_le hq1 (le_max_right _ _))
  have hbase (d : ℕ) (hd : d∈Finset.Icc 1 D) (p : Base) (hp : p∈S d) (i : Fin 4) :
      (2:ℝ)^(zeroEncode p i)≤(q:ℝ)^L' := (hS d hd p hp i).trans hpow
  have hz (d : ℕ) (hd : d∈Finset.Icc 1 D) (v : Fin 4 → ℕ) (hv : v∈zeros (S d)) (i : Fin 4) :
      (2:ℝ)^(v i)≤(q:ℝ)^L := PhysicalDyadicScaleBounds.zero_scale (hS d hd) hv i
  have hfull : ‖TruncatedFullOffDiagonal.value χ T D
      (fun d => blocks N (S d)) (fun d => zeros (S d))‖≤K*T^38*(q:ℝ)^ε := by
    apply hphysical q hq hqc hqQ χ hχ T hT hTq D (hD.trans hpow)
      (fun d => blocks N (S d)) (fun d => zeros (S d))
    · intro d hd _ v hv i
      exact PhysicalDyadicScaleBounds.block_scale (hbase d hd) hfreq hv i
    · intro d hd _ v hv i
      exact (hz d hd v hv i).trans hpow
    · intro d hd hc v hv
      obtain ⟨⟨p,k⟩,hp,rfl⟩ := Finset.mem_image.mp hv
      have ha := hadm d hd hc p (Finset.mem_product.mp hp).1
      simpa only [ActualAllRangeBound.admissible,PhysicalPoissonTerms.encode_modulus,
        PhysicalPoissonTerms.encode_primal] using And.intro ha.1 ha.2.1
    · intro d hd hc v hv
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
      have ha := hadm d hd hc p hp
      simpa only [ZeroAllRangeAssembly.admissible,PhysicalPoissonTerms.zeroEncode_modulus,
        PhysicalPoissonTerms.zeroEncode_primal] using And.intro ha.1 ha.2.2
  have herr := he χ hχ T hT hTq D hD (fun d => zeros (S d)) hz
  rw [OriginalPhysicalBridge.approximation_eq χ (by positivity)] at herr
  have hweight : 1≤T^38*(q:ℝ)^ε := by
    have ht : 1≤T^38 := one_le_pow₀ hT
    have hqε := Real.one_le_rpow hq1 hε.le
    nlinarith
  have hsave : (q:ℝ)^(-(1:ℝ))≤1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by norm_num)
  calc
    _ ≤ ‖FiniteOriginalPoisson.original χ T D (fun d => zeros (S d))-
        TruncatedFullOffDiagonal.value χ T D (fun d => blocks N (S d)) (fun d => zeros (S d))‖+
        ‖TruncatedFullOffDiagonal.value χ T D (fun d => blocks N (S d)) (fun d => zeros (S d))‖ := norm_le_norm_sub_add _ _
    _ ≤ R*(q:ℝ)^(-(1:ℝ))+K*T^38*(q:ℝ)^ε := add_le_add herr hfull
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsave hR.le,mul_le_mul_of_nonneg_left hweight hR.le]

end DirichletWeylBound.OriginalOffDiagonalBound
