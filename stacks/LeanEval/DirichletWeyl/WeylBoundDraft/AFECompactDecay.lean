module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledMinusJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEParameterDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFECompactDecay
open Complex MeasureTheory Set CoupledPoissonWeight CoupledPoissonDomination
open RescaledMinusJets AFEParameterDecay
open scoped ContDiff

/-- Actual normalized AFE derivatives retain rapid scale decay after dilation. -/
lemma rescaled_bound (j : ℕ) (hj : 1≤j) (k : ℕ) (A : ℝ) (hA : 0<A)
    (a : ℝ) (ha : 0<a) (ha1 : a≤1) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)(χ : DirichletCharacter ℂ q)(t Y z : ℝ),0<Y → a≤z →
      ‖iteratedFDeriv ℝ k (fun z : ℝ => GL2AFEWeight.weight χ j t (Y*z)) z‖≤
        C*factor A j (1+|t|) Y := by
  obtain ⟨C,hC,hb⟩ := GL2AFEWeightFullDerivative.exists_iteratedDeriv_full_decay j hj k A hA
  refine ⟨(C/a^k)*a^(-A),by positivity,?_⟩
  intro q χ t Y z hY hz
  have hz0 := ha.trans_le hz
  have hH : 0<1+|t| := by positivity
  have hd : (1+Y*z/(1+|t|)^j)^(-A)≤a^(-A)*factor A j (1+|t|) Y := by
    unfold factor
    convert small_scale_bound hA.le (show 0≤Y/(1+|t|)^j by positivity) ha ha1 hz using 1
    congr 2
    ring
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_dilate (GL2AFEWeightDerivative.contDiffOn_weight χ j hj t) hY hz0,
    norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hY k)]
  have hbound : (Y^k*‖iteratedDeriv k (GL2AFEWeight.weight χ j t) (Y*z)‖)*a^k≤
      C*(a^(-A)*factor A j (1+|t|) Y) := by
    calc
      _ = (Y*a)^k*‖iteratedDeriv k (GL2AFEWeight.weight χ j t) (Y*z)‖ := by rw [mul_pow];ring
      _ ≤ (Y*z)^k*‖iteratedDeriv k (GL2AFEWeight.weight χ j t) (Y*z)‖ := by gcongr
      _ ≤ C*(1+Y*z/(1+|t|)^j)^(-A) := hb q χ t (Y*z) (mul_pos hY hz0)
      _ ≤ _ := mul_le_mul_of_nonneg_left hd hC.le
  calc
    _ ≤ (C*(a^(-A)*factor A j (1+|t|) Y))/a^k := (le_div_iff₀ (pow_pos ha k)).mpr hbound
    _ = _ := by ring

/-- Genuine compact chain rule bounds keep arbitrary AFE scale suppression. -/
lemma weight_comp_bound {K : Set Space} (hK : IsCompact K) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hpos : ∀u,0<f u) {a : ℝ} (ha : 0<a) (ha1 : a≤1)
    (hlower : ∀u∈K,a≤f u) (j : ℕ) (hj : 1≤j) (n : ℕ) (A : ℝ) (hA : 0<A) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ)(χ : DirichletCharacter ℂ q)(t Y : ℝ),0<Y →
      ∀k≤n,∀u∈K,‖iteratedFDeriv ℝ k (fun u => GL2AFEWeight.weight χ j t (Y*f u)) u‖≤
        C*factor A j (1+|t|) Y := by
  choose C hC hb using (fun k => rescaled_bound j hj k A hA a ha ha1)
  let W : ℝ := 1+∑i∈Finset.range (n+1),C i
  have hW : 0<W := by
    have := Finset.sum_nonneg (s:=Finset.range (n+1)) (fun i _ => (hC i).le)
    dsimp [W]
    linarith
  have hw (i : ℕ) (hi : i≤n) : C i≤W := by
    have h := Finset.single_le_sum (fun i _ => (hC i).le)
      (show i∈Finset.range (n+1) from Finset.mem_range.mpr (by omega))
    dsimp [W]
    linarith
  obtain ⟨D,hD,hfD⟩ := compact_jet_bound hK hf n
  refine ⟨(n.factorial:ℝ)*W*D^n,by positivity,?_⟩
  intro q χ t Y hY k hk u hu
  have hE := (factor_pos A j (by positivity : 0<1+|t|) hY.le).le
  have h := norm_iteratedFDeriv_comp_le' (f:=f)
    (g:=fun z : ℝ => GL2AFEWeight.weight χ j t (Y*z)) (n:=k) (N:=∞) (t:=Ioi 0)
    (by rintro _ ⟨v,rfl⟩;exact hpos v) isOpen_Ioi.uniqueDiffOn
    (contDiffOn_rescaled_weight χ j hj t hY) hf (by simp) u
    (C:=W*factor A j (1+|t|) Y) (D:=D)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (hpos u)]
      exact (hb i q χ t Y (f u) hY (hlower u hu)).trans
        (mul_le_mul_of_nonneg_right (hw i (hi.trans hk)) hE))
    (fun i hi hin => (hfD i (hin.trans hk) u hu).trans (by simpa using pow_le_pow_right₀ hD hi))
  apply h.trans
  calc
    _ = ((k.factorial:ℝ)*W*D^k)*factor A j (1+|t|) Y := by ring
    _ ≤ _ := by gcongr

end DirichletWeylBound.AFECompactDecay
