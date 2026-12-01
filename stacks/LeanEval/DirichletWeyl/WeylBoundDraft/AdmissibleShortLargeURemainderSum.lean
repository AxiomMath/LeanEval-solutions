module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLargeURemainder
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRelevantHSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedAmplitudeBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadPhysicalCutoffBudget
public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadPhysicalPacketSum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortLargeURemainderSum
open Complex Real Set MeasureTheory PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortHGaussianNormalized AdmissibleShortLargeURemainder

/-- Actual selected large-U H remainder on one original outer dyadic index. The
full arithmetic coefficient is retained for the subsequent harmonic outer sum. -/
theorem exists_bound {Ap : ℝ}(hAp : 2≤Ap)(hprime : PrimeFieldCharacterSumBound Ap)
    (θ E : ℝ)(hθ : 0<θ)(M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ : ℝ)(K : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(σ : ℝ),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
    ∀s : Finset (Index 4),s⊆AdmissibleShortRetainedHSelection.selected q T K v e σ →
    (∀k∈s,((q:ℝ)*T)^θ≤T^2/center q v.2 (scales k)) →
    ‖∑k∈s,series χ T Δ M v e k σ‖≤C*‖AdmissibleShortHFullFamily.coefficient q v‖*((q:ℝ)*T)^(-E) := by
  obtain ⟨Cc,hCc,hc⟩ := exists_packet_bound hAp hprime θ (E+13+3*AdmissibleShortSmallXCount.exponent M) hθ
  refine ⟨Cc*(2:ℝ)^40*(4/Real.pi),by positivity,?_⟩
  intro q iq hq χ hχ T Δ K v e σ hT hΔ hDT hσ hv s hs hU
  classical
  let Q : ℝ := (q:ℝ)*T
  let N := AdmissibleShortHFullFamily.cutoffs q T M
  let s' := s.filter (fun k => k∈BroadPhysicalPacketCount.relevant N K)
  let A := (4/Real.pi)*‖AdmissibleShortHFullFamily.coefficient q v‖*Q^7
  let D := Cc*(q:ℝ)^6*Q^(-(E+13+3*AdmissibleShortSmallXCount.exponent M))
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hQ : 2≤Q := by dsimp [Q];nlinarith [Real.pi_gt_three]
  have hQ0 : 0<Q := by linarith
  have hT0 : 0≤T := by linarith
  have hA : 0≤A := by dsimp [A];positivity
  have hD : 0≤D := by dsimp [D];positivity
  have hsp : s⊆packets 4 K := by
    intro k hk
    exact (Finset.mem_filter.mp (AdmissibleShortRetainedHSelection.mem_selected.mp (hs hk)).1).1
  have hs's : s'⊆s := Finset.filter_subset ..
  have hs'r : s'⊆BroadPhysicalPacketCount.relevant N K := by intro k hk;exact (Finset.mem_filter.mp hk).2
  have hsame := AdmissibleShortRelevantHSeries.sum_eq χ T Δ M K v e σ
    (fun k => AdmissibleShortRetainedHCore.remainder
      (SelectedCarrierCoreParameters.inner AdmissibleShortRetainedHGeometry.upper)
      (SelectedCarrierCoreParameters.outer AdmissibleShortRetainedHGeometry.lower)
      (AdmissibleShortRetainedHRemainderMatch.radius q T v k)) s hsp
  change (∑k∈s',series χ T Δ M v e k σ)=∑k∈s,series χ T Δ M v e k σ at hsame
  have hmass := BroadPhysicalPacketSum.sum_le s' hs'r (fun _ => 1+(1/2:ℝ))
    (fun _ => by norm_num) (fun _ => by norm_num)
    (fun k => ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖) hA
    (fun k _ => AdmissibleShortRetainedAmplitudeBound.amplitude_le χ hT1 hΔ hDT hQ hv k)
  have hpolynonneg : 0≤BroadPhysicalCutoffBudget.polynomial N := by
    unfold BroadPhysicalCutoffBudget.polynomial
    positivity
  have hpoly := BroadPhysicalCutoffBudget.actual_le hQ M
  have hqQ : (q:ℝ)≤Q := le_mul_of_one_le_right (Nat.cast_nonneg q) hT1
  have hq6 : (q:ℝ)^6≤Q^6 := pow_le_pow_left₀ (Nat.cast_nonneg q) hqQ 6
  have hpower : Q^6*Q^(3*AdmissibleShortSmallXCount.exponent M)*Q^7*
      Q^(-(E+13+3*AdmissibleShortSmallXCount.exponent M))=Q^(-E) := by
    rw [←Real.rpow_natCast Q 6,←Real.rpow_natCast Q 7,
      ←Real.rpow_add hQ0,←Real.rpow_add hQ0,←Real.rpow_add hQ0]
    congr 1
    push_cast
    ring
  rw [←hsame]
  calc
    _ ≤ ∑k∈s',‖series χ T Δ M v e k σ‖ := norm_sum_le _ _
    _ ≤ ∑k∈s',D*((∏i,(scales k i)^(1+(1/2:ℝ)))*
        ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖) := by
      apply Finset.sum_le_sum
      intro k hk
      exact (hc q hq χ hχ T Δ M K v e k σ hT hΔ hDT hσ (hs (hs's hk)) (hU k (hs's hk))).trans_eq (by dsimp [D,Q];ring)
    _ = D*(∑k∈s',(∏i,(scales k i)^(1+(1/2:ℝ)))*
        ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖) := (Finset.mul_sum ..).symm
    _ ≤ D*(BroadPhysicalCutoffBudget.polynomial N*A) :=
      (mul_le_mul_of_nonneg_left hmass hD).trans_eq (by unfold BroadPhysicalCutoffBudget.polynomial;ring)
    _ ≤ (Cc*Q^6*Q^(-(E+13+3*AdmissibleShortSmallXCount.exponent M)))*
        ((2:ℝ)^40*Q^(3*AdmissibleShortSmallXCount.exponent M)*A) := by
      dsimp only [D]
      gcongr
    _ = (Cc*(2:ℝ)^40*(4/Real.pi))*‖AdmissibleShortHFullFamily.coefficient q v‖*
        (Q^6*Q^(3*AdmissibleShortSmallXCount.exponent M)*Q^7*
          Q^(-(E+13+3*AdmissibleShortSmallXCount.exponent M))) := by dsimp [A];ring
    _ = _ := by rw [hpower]

end DirichletWeylBound.AdmissibleShortLargeURemainderSum
