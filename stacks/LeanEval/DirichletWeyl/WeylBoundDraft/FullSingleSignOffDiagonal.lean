module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalGoodSingleSign
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalSignNatural

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullSingleSignOffDiagonal
open Complex OriginalSignSeries

/-- Each complete original raw off-diagonal series, with every positive modulus,
outer variable and primal variable included. The prime-field cancellation input is explicit. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    {ε : ℝ} (hε : 0<ε) : ∃Q₀ K : ℝ,1≤Q₀ ∧ 0<K ∧
    ∀(q : ℕ) [NeZero q],2≤q → q.IsCubeFree' → Q₀≤(q:ℝ) →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀T : ℝ,1≤T → T≤q → ∀b : Bool,
      ‖value χ T b‖≤K*T^38*(q:ℝ)^ε := by
  obtain ⟨M,K₁,hK₁,happrox⟩ := OriginalSignApproximation.exists_approximation 1
  obtain ⟨η,Q₀,K₃,hη,hη₁,hQ₀,hK₃,hgood⟩ :=
    NaturalGoodSingleSign.exists_bound hA hprime (M+3) hε
  obtain ⟨K₂,hK₂,herror⟩ := OriginalSignNatural.exists_error (M+3) hη 1
  refine ⟨Q₀,K₁+K₂+K₃,hQ₀,by positivity,?_⟩
  intro q _ hq hcube hQ χ hχ T hT hTq b
  obtain ⟨N,hcap,happ⟩ := happrox q hq
  have hcap' : (2:ℝ)^N≤(q:ℝ)^(M+3) := by simpa only [Real.rpow_natCast] using hcap
  have h₁ := happ χ T hT hTq b
  have h₂ := herror χ T hq hT hTq b N hcap'
  have h₃ := hgood q hq hcube hQ χ hχ T hT hTq N hcap' b
  have hqr : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hqε : (1:ℝ)≤(q:ℝ)^ε := Real.one_le_rpow hqr hε.le
  have hT38 : (1:ℝ)≤T^38 := one_le_pow₀ hT
  have hsmall : (q:ℝ)^(-(1:ℝ))≤T^38*(q:ℝ)^ε := by
    have hinv : (q:ℝ)^(-(1:ℝ))≤1 := Real.rpow_le_one_of_one_le_of_nonpos hqr (by norm_num)
    have hone : (1:ℝ)≤T^38*(q:ℝ)^ε := one_le_mul_of_one_le_of_one_le hT38 hqε
    exact hinv.trans hone
  have htriangle : ‖value χ T b‖≤
      ‖value χ T b-window χ T b N‖+
      ‖window χ T b N-ModulusWindowSum.value q N (kept χ T η b)‖+
      ‖ModulusWindowSum.value q N (kept χ T η b)‖ := by
    calc
      _ = ‖(value χ T b-window χ T b N)+
          (window χ T b N-ModulusWindowSum.value q N (kept χ T η b))+
          ModulusWindowSum.value q N (kept χ T η b)‖ := by congr 1;ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have hb₁ := mul_le_mul_of_nonneg_left hsmall hK₁.le
  have hb₂ := mul_le_mul_of_nonneg_left hsmall hK₂.le
  nlinarith

end DirichletWeylBound.FullSingleSignOffDiagonal
