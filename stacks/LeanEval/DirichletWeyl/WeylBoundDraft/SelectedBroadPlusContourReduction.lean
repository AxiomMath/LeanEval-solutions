module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedPlusContourReduction
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadHReplacement

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedBroadPlusContourReduction
open Real PhysicalProfileDyadic

/-- The original full broad PLUS H sum is bounded after subtracting just the literal
finite-contour remainder. The genuine zero stratum cancels through the two exact original
finiteNEW replacements, rather than being estimated or silently omitted. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (ε : ℝ) (hε : 0<ε) (M : ℕ) (hM : 182≤M) :
    ∃θ B : ℝ,0<θ ∧ θ≤1/8 ∧ 1≤B ∧
    ∀δ γ : ℝ,0<δ → δ≤min (1/2) (ε/44) → 0<γ → ∃C : ℝ,0<C ∧
    ∀(q : ℕ) [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T : ℝ)(K : ℕ),64*Real.pi*(q:ℝ)^γ≤T →
    (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
    ∀R : DyadicTailSummation.Index → Index 4 → ℝ,(∀v k,0≤R v k) →
    ‖AdmissibleShortBroadHReplacement.broad χ false T (T^δ) M-
      SelectedPrincipalDecomposition.contour χ T (T^δ) θ M K (PrincipalContourChoice.left (ε/2)) R B‖≤
      C*T^δ*T*((q:ℝ)*T)^ε := by
  obtain ⟨θ,B,hθ,hθ1,hB,hcore⟩ := SelectedPlusContourReduction.exists_original_bound hA hprime ε hε M hM
  refine ⟨θ,B,hθ,hθ1,hB,?_⟩
  intro δ γ hδ hδmax hγ
  obtain ⟨C,hC,hc⟩ := hcore δ γ hδ hδmax hγ
  obtain ⟨D,hD,hd⟩ := AdmissibleShortBroadHReplacement.exists_error δ γ hδ hγ M hM
  refine ⟨C+D,by positivity,?_⟩
  intro q iq hq χ hχ T K hT hK R hR
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hT64 : 64*Real.pi≤T :=
    (le_mul_of_one_le_right (by positivity : 0≤64*Real.pi) (Real.one_le_rpow hq1 hγ.le)).trans hT
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hT0 : 0<T := by linarith
  have hQ1 : 1≤(q:ℝ)*T := one_le_mul_of_one_le_of_one_le hq1 hT1
  have hΔ : 1≤T^δ := Real.one_le_rpow hT1 hδ.le
  have hδhalf : δ≤1/2 := hδmax.trans (min_le_left _ _)
  have hsq : (T^δ)^2≤T := by
    rw [←Real.rpow_mul_natCast hT0.le]
    exact (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith : δ*(2:ℝ)≤1)).trans_eq (Real.rpow_one T)
  have he := hd q χ hχ T (T^δ) hT le_rfl hsq false
  have hb := hc q hq χ hχ T K hT hK R hR
  have hM' : (182:ℝ)≤M := by exact_mod_cast hM
  have hp : ((q:ℝ)*T)^(182-(M:ℝ))≤T^δ*T*((q:ℝ)*T)^ε :=
    (Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith)).trans
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hΔ hT1) (Real.one_le_rpow hQ1 hε.le))
  have he' : ‖AdmissibleShortFiniteRestriction.finite χ false T (T^δ) M-
      (AdmissibleShortHFullFamily.zeroResidual χ false T (T^δ) M+
        AdmissibleShortBroadHReplacement.broad χ false T (T^δ) M)‖≤D*T^δ*T*((q:ℝ)*T)^ε := by
    calc
      _ ≤ D*((q:ℝ)*T)^(182-(M:ℝ)) := he
      _ ≤ D*(T^δ*T*((q:ℝ)*T)^ε) := mul_le_mul_of_nonneg_left hp hD.le
      _ = _ := by ring
  have hi : ∀b c f z : ℂ,b-c=(f-(z+c))-(f-(z+b)) := by intros;ring
  rw [hi _ _ (AdmissibleShortFiniteRestriction.finite χ false T (T^δ) M)
    (AdmissibleShortHFullFamily.zeroResidual χ false T (T^δ) M)]
  exact ((norm_sub_le _ _).trans (add_le_add hb he')).trans_eq (by ring)

end DirichletWeylBound.SelectedBroadPlusContourReduction
