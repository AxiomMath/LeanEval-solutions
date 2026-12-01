module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreContourReduction
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedSmallOriginalBridge

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedPlusContourReduction
open Real PhysicalProfileDyadic

/-- The checked large and small families are the two literal parts of the original PLUS
selected profile, with the same threshold and no changed dyadic cutoffs. -/
lemma actual_value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ θ : ℝ) (M K : ℕ) :
    AdmissibleShortActualBranchDecomposition.value χ T Δ θ M K=
      SelectedCoreFamily.value χ T Δ θ M K+SelectedSmallFullFamily.value χ T Δ θ M K := by
  exact SelectedSmallOriginalBridge.value_eq χ T Δ θ M K

/-- The full broad selected PLUS family has Weyl-scale mass after subtracting only
its literal finite-contour remainder. The complementary small-U family is included. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (ε : ℝ) (hε : 0<ε) (M : ℕ) :
    ∃θ B C : ℝ,0<θ ∧ θ≤1/8 ∧ 1≤B ∧ 0<C ∧
    ∀(q : ℕ) [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T δ : ℝ)(K : ℕ),64*Real.pi≤T → 0<δ → δ≤min (1/2) (ε/44) →
    ∀R : DyadicTailSummation.Index → Index 4 → ℝ,(∀v k,0≤R v k) →
    ‖AdmissibleShortActualBranchDecomposition.value χ T (T^δ) θ M K-
      SelectedPrincipalDecomposition.contour χ T (T^δ) θ M K (PrincipalContourChoice.left (ε/2)) R B‖≤
      C*T^δ*T*((q:ℝ)*T)^ε := by
  obtain ⟨θ,S,hθ,hθ1,hS,hs⟩ := SelectedSmallFullFamily.exists_power_width_bound hA hprime ε hε M
  obtain ⟨B,hB,hcore⟩ := SelectedCoreContourReduction.exists_bound hA hprime ε hε
  obtain ⟨C,hC,hc⟩ := hcore θ hθ
  refine ⟨θ,B,C+S,hθ,hθ1,hB,by positivity,?_⟩
  intro q iq hq χ hχ T δ K hT hδ hδmax R hR
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hT0 : 0<T := by linarith
  have hδhalf : δ≤1/2 := hδmax.trans (min_le_left _ _)
  have hδeps : δ≤ε/44 := hδmax.trans (min_le_right _ _)
  have hΔ : 1≤T^δ := Real.one_le_rpow hT1 hδ.le
  have hsq : (T^δ)^2≤T := by
    rw [←Real.rpow_mul_natCast hT0.le]
    exact (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith : δ*(2:ℝ)≤1)).trans_eq (Real.rpow_one T)
  have hw : T^δ≤T^(ε/18) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hlarge := hc q hq χ hχ T (T^δ) M K hT hΔ hsq hw R hR
  have hsmall := hs q hq χ hχ T δ K hT hδ hδmax
  rw [actual_value]
  have heq : ∀a b e : ℂ,a+b-e=(a-e)+b := by intros;ring
  rw [heq]
  exact ((norm_add_le _ _).trans (add_le_add hlarge hsmall)).trans_eq (by ring)

/-- The literal finiteNEW PLUS branch, including its broad truncation error, is now
reduced to zeroResidual and the actual contour remainder alone. Constants remain uniform
in the original conductor, character, height and physical truncation index. -/
theorem exists_original_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (ε : ℝ) (hε : 0<ε) (M : ℕ) (hM : 182≤M) :
    ∃θ B : ℝ,0<θ ∧ θ≤1/8 ∧ 1≤B ∧
    ∀δ γ : ℝ,0<δ → δ≤min (1/2) (ε/44) → 0<γ → ∃C : ℝ,0<C ∧
    ∀(q : ℕ) [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T : ℝ)(K : ℕ),64*Real.pi*(q:ℝ)^γ≤T →
    (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
    ∀R : DyadicTailSummation.Index → Index 4 → ℝ,(∀v k,0≤R v k) →
    ‖AdmissibleShortFiniteRestriction.finite χ false T (T^δ) M-
      (AdmissibleShortHFullFamily.zeroResidual χ false T (T^δ) M+
        SelectedPrincipalDecomposition.contour χ T (T^δ) θ M K (PrincipalContourChoice.left (ε/2)) R B)‖≤
      C*T^δ*T*((q:ℝ)*T)^ε := by
  obtain ⟨θ,B,C,hθ,hθ1,hB,hC,hb⟩ := exists_bound hA hprime ε hε M
  refine ⟨θ,B,hθ,hθ1,hB,?_⟩
  intro δ γ hδ hδmax hγ
  obtain ⟨D,hD,hd⟩ := AdmissibleShortActualBranchDecomposition.exists_error hA hprime δ γ θ hδ hγ hθ M hM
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
  have he := hd q hq χ hχ T (T^δ) K hT le_rfl hsq hK
  have hb' := hb q hq χ hχ T δ K hT64 hδ hδmax R hR
  have hM' : (182:ℝ)≤M := by exact_mod_cast hM
  have hp : ((q:ℝ)*T)^(182-(M:ℝ))≤T^δ*T*((q:ℝ)*T)^ε :=
    (Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith)).trans
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hΔ hT1) (Real.one_le_rpow hQ1 hε.le))
  have he' : ‖AdmissibleShortFiniteRestriction.finite χ false T (T^δ) M-
      (AdmissibleShortHFullFamily.zeroResidual χ false T (T^δ) M+
        AdmissibleShortActualBranchDecomposition.value χ T (T^δ) θ M K)‖≤D*T^δ*T*((q:ℝ)*T)^ε := by
    calc
      _ ≤ D*((q:ℝ)*T)^(182-(M:ℝ)) := he
      _ ≤ D*(T^δ*T*((q:ℝ)*T)^ε) := mul_le_mul_of_nonneg_left hp hD.le
      _ = _ := by ring
  have hi : ∀f z a e : ℂ,f-(z+e)=(f-(z+a))+(a-e) := by intros;ring
  rw [hi _ _ (AdmissibleShortActualBranchDecomposition.value χ T (T^δ) θ M K)]
  exact ((norm_add_le _ _).trans (add_le_add he' hb')).trans_eq (by ring)

end DirichletWeylBound.SelectedPlusContourReduction
