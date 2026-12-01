module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RetainedAFESeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCorePacketCount

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.RetainedAFEBadFamily
open Complex Real PhysicalProfileDyadic HOctantPoisson

/-- A literal AFE-bad subfamily of the original retained full compact H packets. -/
def signed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ ρ : ℝ)
    (M : ℕ) (σ : ℝ) (S : DyadicTailSummation.Index→Signs→Finset (Index 4)) : ℂ := by
  classical
  exact ∑v∈(AdmissibleShortDyadicWindow.good ((q:ℝ)*T)).filter (DyadicTailMajorant.bad ((q:ℝ)*T) ρ),∑e : Signs,
    ∑k∈S v e,AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff

/-- Arbitrary original AFE-tail saving, uniformly in the physical cutoff K and every selected
subfamily. In particular this applies before splitting large and small U. -/
theorem exists_bound (ρ B : ℝ) (hρ : 0<ρ) (hB : 0<B) (M : ℕ) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T Δ σ : ℝ) (K : ℕ)(S : DyadicTailSummation.Index→Signs→Finset (Index 4)),
      64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 →
      (∀v e,S v e⊆AdmissibleShortRetainedHSelection.selected q T K v e σ) →
      ‖signed χ T Δ ρ M σ S‖≤C*((q:ℝ)*T)^(-B) := by
  classical
  obtain ⟨C,hC,hb⟩ := RetainedAFESeries.exists_bad_bound ρ (B+2) hρ (by linarith) M
  obtain ⟨D,hD,hcount⟩ := SelectedCorePacketCount.exists_bound 1 (by norm_num)
  obtain ⟨E,hE,houter⟩ := AdmissibleShortOuterMass.exists_weighted_bound 1 (by norm_num)
  refine ⟨8*C*D*E,by positivity,?_⟩
  intro q _ χ hχ T Δ σ K S hT hΔ hDT hσ hS
  let Q : ℝ := (q:ℝ)*T
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hQ : 2≤Q := by dsimp [Q];nlinarith [Real.pi_gt_three]
  have hQ0 : 0<Q := by linarith
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hΔ0 : 0<Δ := by linarith
  have hcard (v : DyadicTailSummation.Index) (hv : v∈((AdmissibleShortDyadicWindow.good Q).filter (DyadicTailMajorant.bad Q ρ))) (e : Signs) :
      ((S v e).card:ℝ)≤D*Q := by
    have hh : (S v e).card≤
        (AdmissibleShortRetainedHSelection.selected q T K v e σ).card := Finset.card_le_card (hS v e)
    exact (by exact_mod_cast hh : ((S v e).card:ℝ)≤
      ((AdmissibleShortRetainedHSelection.selected q T K v e σ).card:ℝ)).trans
      (by simpa only [Real.rpow_one] using hcount q T σ K v e hT hσ (Finset.mem_filter.mp hv).1)
  have hterm (v : DyadicTailSummation.Index) (hv : v∈(AdmissibleShortDyadicWindow.good Q).filter (DyadicTailMajorant.bad Q ρ)) (e : Signs)
      (k : Index 4) (_hk : k∈S v e) :
      ‖AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff‖≤
        C*‖AdmissibleShortHFullFamily.coefficient q v‖*Q^(-(B+2)) :=
    hb q χ hχ T Δ σ v e k hΔ hDT hQ (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
  have hmass : (∑v∈((AdmissibleShortDyadicWindow.good Q).filter (DyadicTailMajorant.bad Q ρ)),‖AdmissibleShortHFullFamily.coefficient q v‖)≤E*Q :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (by intros;positivity)).trans (by simpa only [Real.rpow_one] using houter q Q hQ)
  have hp : Q^(-(B+2))*Q*Q=Q^(-B) := by
    calc
      _ = Q^(-(B+2))*Q^(1:ℝ)*Q^(1:ℝ) := by simp only [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hQ0,←Real.rpow_add hQ0];congr 1;ring
  unfold signed
  calc
    _ ≤ ∑v∈((AdmissibleShortDyadicWindow.good Q).filter (DyadicTailMajorant.bad Q ρ)),∑e : Signs,
        ∑k∈S v e,
          ‖AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v _=>
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun e _=>norm_sum_le _ _))))
    _ ≤ ∑v∈((AdmissibleShortDyadicWindow.good Q).filter (DyadicTailMajorant.bad Q ρ)),∑e : Signs,
        ((S v e).card:ℝ)*
          (C*‖AdmissibleShortHFullFamily.coefficient q v‖*Q^(-(B+2))) := by
      apply Finset.sum_le_sum
      intro v hv
      apply Finset.sum_le_sum
      intro e _
      calc
        _ ≤ ∑_k∈S v e,
            C*‖AdmissibleShortHFullFamily.coefficient q v‖*Q^(-(B+2)) :=
          Finset.sum_le_sum (fun k hk=>hterm v hv e k hk)
        _ = _ := by simp
    _ ≤ ∑v∈((AdmissibleShortDyadicWindow.good Q).filter (DyadicTailMajorant.bad Q ρ)),∑_e : Signs,
        (D*Q)*(C*‖AdmissibleShortHFullFamily.coefficient q v‖*Q^(-(B+2))) := by
      apply Finset.sum_le_sum
      intro v hv
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_right (hcard v hv e) (by positivity)
    _ = (8*C*D)*(Q^(-(B+2))*Q)*
        (∑v∈((AdmissibleShortDyadicWindow.good Q).filter (DyadicTailMajorant.bad Q ρ)),‖AdmissibleShortHFullFamily.coefficient q v‖) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      norm_num
      ring
    _ ≤ (8*C*D)*(Q^(-(B+2))*Q)*(E*Q) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = (8*C*D*E)*(Q^(-(B+2))*Q*Q) := by ring
    _ = _ := by rw [hp]

end DirichletWeylBound.RetainedAFEBadFamily
