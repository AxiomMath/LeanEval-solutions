module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedSmallNonprincipal
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCorePacketCount

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedSmallNonprincipalFamily
open Complex Real PhysicalProfileDyadic HOctantPoisson

/-- The actual nonprincipal sum on the true narrow AFE family and original small-U selector. -/
def signed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T Δ ρ θ : ℝ) (M K : ℕ) (σ c : ℝ) : ℂ :=
  ∑v∈AdmissibleShortZeroNarrow.indices ((q:ℝ)*T) ρ,∑e : Signs,
    ∑k∈AdmissibleShortActualBranchDecomposition.small q T θ K v e σ,
      SelectedSmallNonprincipal.term χ T Δ M v e k σ c

def value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T Δ ρ θ : ℝ) (M K : ℕ) (c : ℝ) : ℂ :=
  signed χ T Δ ρ θ M K 1 c+signed χ T Δ ρ θ M K (-1) c

/-- Genuine narrow original nonprincipal summation is uniform in both arbitrary cutoffs. -/
theorem exists_signed_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (a : ℝ) (ha : 0<a) (ha1 : a≤1) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T Δ σ : ℝ) (M K : ℕ),64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 →
      ‖signed χ T Δ a a M K σ a‖≤C*Δ^23*T*((q:ℝ)*T)^(34*a) := by
  classical
  obtain ⟨C,hC,hb⟩ := SelectedSmallNonprincipal.exists_bound hA hprime ha ha1
  obtain ⟨D,hD,hcount⟩ := SelectedCorePacketCount.exists_bound a ha
  obtain ⟨E,hE,houter⟩ := AdmissibleShortOuterMass.exists_weighted_bound a ha
  refine ⟨8*C*D*E,by positivity,?_⟩
  intro q _ hq χ hχ T Δ σ M K hT hΔ hDT hσ
  let Q : ℝ := (q:ℝ)*T
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hQ : 2≤Q := by dsimp [Q];nlinarith [Real.pi_gt_three]
  have hQ0 : 0<Q := by linarith
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hΔ0 : 0<Δ := by linarith
  have hcard (v : DyadicTailSummation.Index) (hv : v∈AdmissibleShortZeroNarrow.indices Q a) (e : Signs) :
      ((AdmissibleShortActualBranchDecomposition.small q T a K v e σ).card:ℝ)≤D*Q^a := by
    have hh : (AdmissibleShortActualBranchDecomposition.small q T a K v e σ).card≤
        (AdmissibleShortRetainedHSelection.selected q T K v e σ).card := Finset.card_le_card (Finset.filter_subset ..)
    exact (by exact_mod_cast hh : ((AdmissibleShortActualBranchDecomposition.small q T a K v e σ).card:ℝ)≤
      ((AdmissibleShortRetainedHSelection.selected q T K v e σ).card:ℝ)).trans
      (hcount q T σ K v e hT hσ (Finset.mem_filter.mp hv).1)
  have hterm (v : DyadicTailSummation.Index) (hv : v∈AdmissibleShortZeroNarrow.indices Q a) (e : Signs)
      (k : Index 4) (hk : k∈AdmissibleShortActualBranchDecomposition.small q T a K v e σ) :
      ‖SelectedSmallNonprincipal.term χ T Δ M v e k σ a‖≤
        C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^23*T*Q^(32*a) := by
    have ht := hb q hq χ hχ T Δ σ a M K v e k hT hΔ hDT hσ ha.le (Finset.mem_filter.mp hv).1 hk
    have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
    have he : 21*a+11*a=32*a := by ring
    rw [he] at ht
    apply ht.trans
    calc
      _ ≤ (C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^23*Q^(32*a))*T :=
        le_mul_of_one_le_right (by positivity) hT1
      _ = _ := by ring
  have hmass : (∑v∈AdmissibleShortZeroNarrow.indices Q a,‖AdmissibleShortHFullFamily.coefficient q v‖)≤E*Q^a :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (by intros;positivity)).trans (houter q Q hQ)
  have hp : Q^(32*a)*Q^a*Q^a=Q^(34*a) := by
    rw [←Real.rpow_add hQ0,←Real.rpow_add hQ0]
    congr 1
    ring
  unfold signed
  calc
    _ ≤ ∑v∈AdmissibleShortZeroNarrow.indices Q a,∑e : Signs,
        ∑k∈AdmissibleShortActualBranchDecomposition.small q T a K v e σ,
          ‖SelectedSmallNonprincipal.term χ T Δ M v e k σ a‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v _=>
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun e _=>norm_sum_le _ _))))
    _ ≤ ∑v∈AdmissibleShortZeroNarrow.indices Q a,∑e : Signs,
        ((AdmissibleShortActualBranchDecomposition.small q T a K v e σ).card:ℝ)*
          (C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^23*T*Q^(32*a)) := by
      apply Finset.sum_le_sum
      intro v hv
      apply Finset.sum_le_sum
      intro e _
      calc
        _ ≤ ∑_k∈AdmissibleShortActualBranchDecomposition.small q T a K v e σ,
            C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^23*T*Q^(32*a) :=
          Finset.sum_le_sum (fun k hk=>hterm v hv e k hk)
        _ = _ := by simp
    _ ≤ ∑v∈AdmissibleShortZeroNarrow.indices Q a,∑_e : Signs,
        (D*Q^a)*(C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^23*T*Q^(32*a)) := by
      apply Finset.sum_le_sum
      intro v hv
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_right (hcard v hv e) (by positivity)
    _ = (8*C*D*Δ^23*T)*(Q^(32*a)*Q^a)*
        (∑v∈AdmissibleShortZeroNarrow.indices Q a,‖AdmissibleShortHFullFamily.coefficient q v‖) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      norm_num
      ring
    _ ≤ (8*C*D*Δ^23*T)*(Q^(32*a)*Q^a)*(E*Q^a) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = (8*C*D*E)*Δ^23*T*(Q^(32*a)*Q^a*Q^a) := by ring
    _ = _ := by rw [hp]

/-- Both original spatial/carrier signs are included in the narrow nonprincipal family. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (a : ℝ) (ha : 0<a) (ha1 : a≤1) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T Δ : ℝ) (M K : ℕ),64*Real.pi≤T → 1≤Δ → Δ^2≤T →
      ‖value χ T Δ a a M K a‖≤C*Δ^23*T*((q:ℝ)*T)^(34*a) := by
  obtain ⟨C,hC,hb⟩ := exists_signed_bound hA hprime a ha ha1
  refine ⟨2*C,by positivity,?_⟩
  intro q _ hq χ hχ T Δ M K hT hΔ hDT
  have hp := hb q hq χ hχ T Δ 1 M K hT hΔ hDT (by norm_num)
  have hm := hb q hq χ hχ T Δ (-1) M K hT hΔ hDT (by norm_num)
  exact (norm_add_le _ _).trans ((add_le_add hp hm).trans_eq (by ring))

end DirichletWeylBound.SelectedSmallNonprincipalFamily
