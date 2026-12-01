module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalGoodSingleSignBridge
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalSingleSignBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalGoodAssembly

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalGoodSingleSign
open Complex NaturalGoodSingleSignBridge NaturalGoodAssembly

/-- The genuine finite-window natural-good original series has the original offdiagonal bound.
The finite-field cancellation input, cube-freeness and primitive character are explicit. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (L : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃η Q₀ K : ℝ,0<η ∧ η≤1 ∧ 1≤Q₀ ∧ 0<K ∧
      ∀(q : ℕ) [NeZero q],2≤q → q.IsCubeFree' → Q₀≤q →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T : ℝ,1≤T → T≤q →
      ∀N : ℕ,(2:ℝ)^N≤(q:ℝ)^L →
      ∀b : Bool,‖ModulusWindowSum.value q N (OriginalSignSeries.kept χ T η b)‖≤K*T^38*(q:ℝ)^ε := by
  let E : ℝ := max 5 L
  have h5 : (5:ℝ)≤E := le_max_left _ _
  have hL : (L:ℝ)≤E := le_max_right _ _
  obtain ⟨η,Q₀,K,hη,hη1,hQ₀,hK,hb⟩ :=
    OriginalSingleSignBound.exists_bound hA hprime (show 0≤E by linarith) hε
  refine ⟨η/2,Q₀,K,by positivity,by linarith,hQ₀,hK,?_⟩
  intro q _ hq hqc hqQ χ hχ T hT hTq N hN b
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hcap : (2:ℝ)^N≤(q:ℝ)^E := hN.trans (by
    rw [← Real.rpow_natCast (q:ℝ) L]
    exact Real.rpow_le_rpow_of_exponent_le hq1 hL)
  rw [NaturalGoodSingleSignBridge.value_eq_original χ T (η/2) hq hT hTq (by linarith) N b]
  refine hb q hq hqc hqQ χ hχ T hT hTq (q^3) ?_ (NaturalGoodSets.bases q T (η/2) N) ?_ ?_ b
  · push_cast
    rw [← Real.rpow_natCast (q:ℝ) 3]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num;linarith)
  · intro d hd p hp i
    exact NaturalGoodSets.base_scale_bound hq (by linarith) hTq (by linarith)
      (Finset.mem_Icc.mp hd).1 h5 hcap hp i
  · intro d hd _ p hp
    exact bases_admissible hq (by linarith) hη.le (Finset.mem_Icc.mp hd).1 hp

end DirichletWeylBound.NaturalGoodSingleSign
