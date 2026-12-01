module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedSmallFullFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedSmallOriginalBridge
open Complex Real PhysicalProfileDyadic HOctantPoisson

/-- The unchanged actual large-U core branch, with all original broad dyadics. -/
def largeSigned {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ θ : ℝ) (M K : ℕ) (σ : ℝ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    ∑k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,
      AdmissibleShortActualBranchDecomposition.coreSeries χ T Δ M v e k σ

def largeValue {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ θ : ℝ) (M K : ℕ) : ℂ :=
  largeSigned χ T Δ θ M K 1+largeSigned χ T Δ θ M K (-1)

/-- Exact source-level match with the original actual branch decomposition. -/
lemma value_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ θ : ℝ) (M K : ℕ) :
    AdmissibleShortActualBranchDecomposition.value χ T Δ θ M K=
      largeValue χ T Δ θ M K+SelectedSmallFullFamily.value χ T Δ θ M K := by
  unfold AdmissibleShortActualBranchDecomposition.value AdmissibleShortActualBranchDecomposition.signed
    largeValue largeSigned SelectedSmallFullFamily.value SelectedSmallFullFamily.signed
  simp only [Finset.sum_add_distrib]
  ring

/-- The true original finiteNEW replacement retains zeroResidual and the entire large-U core;
its only extra error is the proved original retained-profile AFE tail. -/
theorem exists_narrow_error {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (δ γ θ ρ B : ℝ) (hδ : 0<δ) (hγ : 0<γ) (hθ : 0<θ) (hρ : 0<ρ) (hB : 0<B)
    (M : ℕ) (hM : 182≤M) :
    ∃C D : ℝ,0<C ∧ 0<D ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀(T Δ : ℝ)(K : ℕ),
      64*Real.pi*(q:ℝ)^γ≤T → T^δ≤Δ → Δ^2≤T →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      ‖AdmissibleShortFiniteRestriction.finite χ false T Δ M-
        (AdmissibleShortHFullFamily.zeroResidual χ false T Δ M+largeValue χ T Δ θ M K+
          SelectedSmallNarrowFamily.value χ T Δ ρ θ M K)‖≤
        C*((q:ℝ)*T)^(182-(M:ℝ))+D*((q:ℝ)*T)^(-B) := by
  obtain ⟨C,hC,hc⟩ := AdmissibleShortActualBranchDecomposition.exists_error hA hprime δ γ θ hδ hγ hθ M hM
  obtain ⟨D,hD,hd⟩ := SelectedSmallFullFamily.exists_replacement_bound ρ B hρ hB M
  refine ⟨C,D,hC,hD,?_⟩
  intro q _ hq χ hχ T Δ K hT hΔ hDT hK
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hT64 : 64*Real.pi≤T :=
    (le_mul_of_one_le_right (by positivity : 0≤64*Real.pi) (Real.one_le_rpow hq1 hγ.le)).trans hT
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hΔ1 : 1≤Δ := (Real.one_le_rpow hT1 hδ.le).trans hΔ
  have he := hc q hq χ hχ T Δ K hT hΔ hDT hK
  have hb := hd q χ hχ T Δ θ K hT64 hΔ1 hDT
  rw [value_eq] at he
  have hi : AdmissibleShortFiniteRestriction.finite χ false T Δ M-
      (AdmissibleShortHFullFamily.zeroResidual χ false T Δ M+largeValue χ T Δ θ M K+
        SelectedSmallNarrowFamily.value χ T Δ ρ θ M K)=
      (AdmissibleShortFiniteRestriction.finite χ false T Δ M-
        (AdmissibleShortHFullFamily.zeroResidual χ false T Δ M+
          (largeValue χ T Δ θ M K+SelectedSmallFullFamily.value χ T Δ θ M K)))+
      (SelectedSmallFullFamily.value χ T Δ θ M K-SelectedSmallNarrowFamily.value χ T Δ ρ θ M K) := by ring
  rw [hi]
  exact (norm_add_le _ _).trans (add_le_add he hb)

end DirichletWeylBound.SelectedSmallOriginalBridge
