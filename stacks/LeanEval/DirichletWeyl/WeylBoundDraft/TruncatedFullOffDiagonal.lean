module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TruncatedNonzeroOffDiagonal
public import LeanEval.DirichletWeyl.WeylBoundDraft.TruncatedZeroOffDiagonal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TruncatedFullOffDiagonal
open Complex Real

/-- Both signs, all eight nonzero octants and every zero-coordinate pattern, with
the literal finite outer cubic-AFE coefficient `(1/2)*(4/d)`. -/
def value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (N : ℕ)
    (S : ℕ → Finset NonoscillatoryDyadicAssembly.Index)
    (Z : ℕ → Finset ZeroDyadicAssembly.Index) : ℂ :=
  TruncatedNonzeroOffDiagonal.value χ T N S+TruncatedZeroOffDiagonal.value χ T N Z

/-- Full finite off-diagonal estimate. The only cancellation premise is explicit;
no modulus, AFE, or spectral truncation identity is assumed by this statement. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    {L ε : ℝ} (hL : 0≤L) (hε : 0<ε) :
    ∃ η Q₀ K : ℝ,0<η ∧ η≤1 ∧ 1≤Q₀ ∧ 0<K ∧
      ∀ (q : ℕ) [NeZero q],2≤q → q.IsCubeFree' → Q₀≤q →
      ∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀ T : ℝ,1≤T → T≤q →
      ∀ N : ℕ,(N:ℝ)≤(q:ℝ)^L →
      ∀ S : ℕ → Finset NonoscillatoryDyadicAssembly.Index,
      ∀ Z : ℕ → Finset ZeroDyadicAssembly.Index,
      (∀ d∈Finset.Icc 1 N,d.Coprime q → ∀ v∈S d,∀ i,(2:ℝ)^(v i)≤(q:ℝ)^L) →
      (∀ d∈Finset.Icc 1 N,d.Coprime q → ∀ v∈Z d,∀ i,(2:ℝ)^(v i)≤(q:ℝ)^L) →
      (∀ d∈Finset.Icc 1 N,d.Coprime q → ∀ v∈S d,ActualAllRangeBound.admissible q T η v) →
      (∀ d∈Finset.Icc 1 N,d.Coprime q → ∀ v∈Z d,ZeroAllRangeAssembly.admissible q T η v) →
      ‖value χ T N S Z‖≤K*T^38*(q:ℝ)^ε := by
  obtain ⟨ηn,Qn,Kn,hηn,hηn1,hQn,hKn,hn⟩ := TruncatedNonzeroOffDiagonal.exists_bound hA hprime hL hε
  obtain ⟨ηz,Qz,Kz,hηz,hηz1,hQz,hKz,hz⟩ := TruncatedZeroOffDiagonal.exists_bound hL hε
  refine ⟨min ηn ηz,max Qn Qz,Kn+Kz,lt_min hηn hηz,
    (min_le_left _ _).trans hηn1,hQn.trans (le_max_left _ _),by positivity,?_⟩
  intro q _ hq2 hq hqQ χ hχ T hT hTq N hN S Z hS hZ hadmS hadmZ
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hpn : (q:ℝ)^(min ηn ηz)≤(q:ℝ)^ηn := Real.rpow_le_rpow_of_exponent_le hq1 (min_le_left _ _)
  have hpz : (q:ℝ)^(min ηn ηz)≤(q:ℝ)^ηz := Real.rpow_le_rpow_of_exponent_le hq1 (min_le_right _ _)
  have hn' : ‖TruncatedNonzeroOffDiagonal.value χ T N S‖≤Kn*T^38*(q:ℝ)^ε := by
    apply hn q hq2 hq ((le_max_left _ _).trans hqQ) χ hχ T hT hTq N hN S hS
    intro d hd hc v hv
    have hh := hadmS d hd hc v hv
    refine ⟨hh.1,hh.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_left hpn (by positivity)
  have hz' : ‖TruncatedZeroOffDiagonal.value χ T N Z‖≤Kz*T^13*(q:ℝ)^ε := by
    apply hz q hq2 hq ((le_max_right _ _).trans hqQ) χ hχ T hT hTq N hN Z hZ
    intro d hd hc v hv
    have hh := hadmZ d hd hc v hv
    refine ⟨hh.1,hh.2.trans ?_⟩
    gcongr
  calc
    _ ≤ ‖TruncatedNonzeroOffDiagonal.value χ T N S‖+‖TruncatedZeroOffDiagonal.value χ T N Z‖ := norm_add_le _ _
    _ ≤ Kn*T^38*(q:ℝ)^ε+Kz*T^13*(q:ℝ)^ε := add_le_add hn' hz'
    _ ≤ Kn*T^38*(q:ℝ)^ε+Kz*T^38*(q:ℝ)^ε := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (show (13:ℕ)≤38 by norm_num)) hKz.le)
        (by positivity))
    _ = _ := by ring

end DirichletWeylBound.TruncatedFullOffDiagonal
