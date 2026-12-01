module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualAllRangeBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.OuterHarmonicWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TruncatedNonzeroOffDiagonal
open Complex Real
open NonoscillatoryDyadicAssembly (Index)

/-- The finite nonzero-frequency part of the actual cubic-AFE off-diagonal, with
its coefficient `(1/2)*(4/d)` and coprimality restriction retained. -/
def value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    (N : ℕ) (S : ℕ → Finset Index) : ℂ :=
  ∑ d ∈ Finset.Icc 1 N, if d.Coprime q then
    (2/(d : ℂ))*(ActualPlusPhysicalSum.original χ T d (S d)+
      ActualMinusPhysicalSum.original χ T d (S d)) else 0

/-- The genuine outer harmonic weight does not change the fixed height exponent.
Infinite truncation errors and zero modes are separate obligations. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    {L ε : ℝ} (hL : 0≤L) (hε : 0<ε) :
    ∃ η Q₀ K : ℝ,0<η ∧ η≤1 ∧ 1≤Q₀ ∧ 0<K ∧
      ∀ (q : ℕ) [NeZero q],2≤q → q.IsCubeFree' → Q₀≤q →
      ∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀ T : ℝ,1≤T → T≤q →
      ∀ N : ℕ,(N:ℝ)≤(q:ℝ)^L → ∀ S : ℕ → Finset Index,
      (∀ d∈Finset.Icc 1 N,d.Coprime q → ∀ v∈S d,∀ i,(2:ℝ)^(v i)≤(q:ℝ)^L) →
      (∀ d∈Finset.Icc 1 N,d.Coprime q → ∀ v∈S d,ActualAllRangeBound.admissible q T η v) →
      ‖value χ T N S‖ ≤ K*T^38*(q:ℝ)^ε := by
  obtain ⟨η,Q₀,K,hη,hη1,hQ₀,hK,hb⟩ := ActualAllRangeBound.exists_bound hA hprime hL (show 0<ε/2 by positivity)
  refine ⟨η,Q₀,2*K*(1+L/(ε/2)),hη,hη1,hQ₀,by positivity,?_⟩
  intro q _ hq2 hq hqQ χ hχ T hT hTq N hN S hscale hadm
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hqp : (0:ℝ)<q := zero_lt_one.trans_le hq1
  have hterm (d : ℕ) (hd : d∈Finset.Icc 1 N) :
      ‖if d.Coprime q then (2/(d:ℂ))*(ActualPlusPhysicalSum.original χ T d (S d)+
        ActualMinusPhysicalSum.original χ T d (S d)) else 0‖ ≤
      2*(d:ℝ)⁻¹*(K*T^38*(q:ℝ)^(ε/2)) := by
    have hd0 : (0:ℝ)<d := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hd).1)
    split_ifs with hc
    · rw [norm_mul, norm_div]
      have he : ‖(2:ℂ)‖/‖(d:ℂ)‖=2*(d:ℝ)⁻¹ := by simp [div_eq_mul_inv]
      rw [he]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (hb q hq2 hq hqQ χ hχ T d hT hTq hd0 (S d) (hscale d hd hc) (hadm d hd hc))) (by positivity)
    · simp only [norm_zero]
      positivity
  have hh := OuterHarmonicWeight.sum_inv_le hq1 hL (show 0<ε/2 by positivity) N hN
  calc
    _ ≤ ∑ d∈Finset.Icc 1 N,2*(d:ℝ)⁻¹*(K*T^38*(q:ℝ)^(ε/2)) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = 2*(∑ d∈Finset.Icc 1 N,(d:ℝ)⁻¹)*(K*T^38*(q:ℝ)^(ε/2)) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 2*((1+L/(ε/2))*(q:ℝ)^(ε/2))*(K*T^38*(q:ℝ)^(ε/2)) := by gcongr
    _ = (2*K*(1+L/(ε/2)))*T^38*(q:ℝ)^ε := by
      rw [show 2*((1+L/(ε/2))*(q:ℝ)^(ε/2))*(K*T^38*(q:ℝ)^(ε/2))=
        (2*K*(1+L/(ε/2)))*T^38*((q:ℝ)^(ε/2)*(q:ℝ)^(ε/2)) by ring,
        ← Real.rpow_add hqp,show ε/2+ε/2=ε by ring]

end DirichletWeylBound.TruncatedNonzeroOffDiagonal
