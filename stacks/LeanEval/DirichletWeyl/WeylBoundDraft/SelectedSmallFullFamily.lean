module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RetainedAFEBadFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedSmallNarrowWidth

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedSmallFullFamily
open Complex Real PhysicalProfileDyadic HOctantPoisson

/-- The exact broad original complementary selected H family. -/
def signed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ θ : ℝ) (M K : ℕ) (σ : ℝ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    ∑k∈AdmissibleShortActualBranchDecomposition.small q T θ K v e σ,
      AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff

def value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ θ : ℝ) (M K : ℕ) : ℂ :=
  signed χ T Δ θ M K 1+signed χ T Δ θ M K (-1)

/-- An exact original family identity before any principal/nonprincipal split. -/
lemma signed_split {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ θ ρ σ : ℝ) (M K : ℕ) :
    signed χ T Δ θ M K σ=SelectedSmallNarrowFamily.signed χ T Δ ρ θ M K σ+
      RetainedAFEBadFamily.signed χ T Δ ρ M σ
        (fun v e=>AdmissibleShortActualBranchDecomposition.small q T θ K v e σ) := by
  classical
  unfold signed SelectedSmallNarrowFamily.signed RetainedAFEBadFamily.signed AdmissibleShortZeroNarrow.indices
  simpa only [not_not] using (Finset.sum_filter_add_sum_filter_not
    (AdmissibleShortDyadicWindow.good ((q:ℝ)*T)) (fun v=>¬DyadicTailMajorant.bad ((q:ℝ)*T) ρ v)
    (fun v=>∑e : Signs,∑k∈AdmissibleShortActualBranchDecomposition.small q T θ K v e σ,
      AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff)).symm

/-- Quantitative genuine broad-to-narrow replacement with arbitrary AFE saving and no omitted
principal or transition contribution. No finite-field estimate is needed for this replacement. -/
theorem exists_replacement_bound (ρ B : ℝ) (hρ : 0<ρ) (hB : 0<B) (M : ℕ) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive →
      ∀(T Δ θ : ℝ) (K : ℕ),64*Real.pi≤T → 1≤Δ → Δ^2≤T →
      ‖value χ T Δ θ M K-SelectedSmallNarrowFamily.value χ T Δ ρ θ M K‖≤C*((q:ℝ)*T)^(-B) := by
  obtain ⟨C,hC,hb⟩ := RetainedAFEBadFamily.exists_bound ρ B hρ hB M
  refine ⟨2*C,by positivity,?_⟩
  intro q _ χ hχ T Δ θ K hT hΔ hDT
  have hp := hb q χ hχ T Δ 1 K
    (fun v e=>AdmissibleShortActualBranchDecomposition.small q T θ K v e 1) hT hΔ hDT (by norm_num)
    (fun _ _=>Finset.filter_subset ..)
  have hm := hb q χ hχ T Δ (-1) K
    (fun v e=>AdmissibleShortActualBranchDecomposition.small q T θ K v e (-1)) hT hΔ hDT (by norm_num)
    (fun _ _=>Finset.filter_subset ..)
  unfold value SelectedSmallNarrowFamily.value
  rw [signed_split χ T Δ θ ρ 1 M K,signed_split χ T Δ θ ρ (-1) M K]
  have he : ∀a b c d : ℂ,(a+b+(c+d))-(a+c)=b+d := by intros;ring
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hp hm).trans_eq (by ring))

/-- Full original broad complementary family, now including its quantitatively bounded AFE tail. -/
theorem exists_power_width_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (η : ℝ) (hη : 0<η) (M : ℕ) :
    ∃a C : ℝ,0<a ∧ a≤1/8 ∧ 0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T δ : ℝ) (K : ℕ),64*Real.pi≤T → 0<δ → δ≤min (1/2) (η/44) →
      ‖value χ T (T^δ) a M K‖≤C*T^δ*T*((q:ℝ)*T)^η := by
  obtain ⟨a,C,ha,ha1,hC,hb⟩ := SelectedSmallNarrowWidth.exists_power_width_bound hA hprime η hη
  obtain ⟨D,hD,hd⟩ := exists_replacement_bound a 1 ha (by norm_num) M
  refine ⟨a,C+D,ha,ha1,by positivity,?_⟩
  intro q _ hq χ hχ T δ K hT hδ hδmax
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hT0 : 0<T := by linarith
  have hQ : 1≤(q:ℝ)*T := one_le_mul_of_one_le_of_one_le hq1 hT1
  have hΔ1 : 1≤T^δ := Real.one_le_rpow hT1 hδ.le
  have hs : (T^δ)^2≤T := by
    rw [←Real.rpow_mul_natCast hT0.le]
    have hh : δ≤1/2 := hδmax.trans (min_le_left _ _)
    exact (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith : δ*(2:ℝ)≤1)).trans_eq (Real.rpow_one T)
  have hn := hb q hq χ hχ T δ M K hT hδ hδmax
  have he := hd q χ hχ T (T^δ) a K hT hΔ1 hs
  have hl : ((q:ℝ)*T)^(-(1:ℝ))≤T^δ*T*((q:ℝ)*T)^η := by
    have hleft := Real.rpow_le_one_of_one_le_of_nonpos hQ (by norm_num : -(1:ℝ)≤0)
    exact hleft.trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hΔ1 hT1)
      (Real.one_le_rpow hQ hη.le))
  have hi : value χ T (T^δ) a M K=SelectedSmallNarrowFamily.value χ T (T^δ) a a M K+
      (value χ T (T^δ) a M K-SelectedSmallNarrowFamily.value χ T (T^δ) a a M K) := by ring
  rw [hi]
  apply (norm_add_le _ _).trans
  exact (add_le_add hn (he.trans (mul_le_mul_of_nonneg_left hl hD.le))).trans_eq (by ring)

end DirichletWeylBound.SelectedSmallFullFamily
