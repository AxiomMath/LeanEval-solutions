module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLargeURemainderSum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortLargeURemainderFamily
open Complex Real Set MeasureTheory PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortHGaussianNormalized

/-- The actual selected large-U subfamily; the complementary branch is retained
as a separate small-U/transition obligation. -/
def selected (q : ℕ)(T θ : ℝ)(K : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(σ : ℝ) : Finset (Index 4) := by
  classical
  exact (AdmissibleShortRetainedHSelection.selected q T K v e σ).filter
    (fun k => ((q:ℝ)*T)^θ≤T^2/center q v.2 (scales k))

def signed {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ θ : ℝ)(M K : ℕ)(σ : ℝ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    ∑k∈selected q T θ K v e σ,AdmissibleShortLargeURemainder.series χ T Δ M v e k σ

def value {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ θ : ℝ)(M K : ℕ) : ℂ :=
  signed χ T Δ θ M K 1+signed χ T Δ θ M K (-1)

/-- Original dyadic and arithmetic outer summation preserves arbitrary Q saving
for every spatial sign, with no dependence on the physical truncation K. -/
theorem exists_signed_bound {Ap : ℝ}(hAp : 2≤Ap)(hprime : PrimeFieldCharacterSumBound Ap)
    (θ E : ℝ)(hθ : 0<θ)(M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ : ℝ)(K : ℕ)(σ : ℝ),64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 →
    ‖signed χ T Δ θ M K σ‖≤C*((q:ℝ)*T)^(-E) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortLargeURemainderSum.exists_bound hAp hprime θ (E+1) hθ M
  obtain ⟨D,hD,hd⟩ := AdmissibleShortOuterMass.exists_weighted_bound 1 (by norm_num)
  refine ⟨8*C*D,by positivity,?_⟩
  intro q iq hq χ hχ T Δ K σ hT hΔ hDT hσ
  classical
  let Q : ℝ := (q:ℝ)*T
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hQ : 2≤Q := by dsimp [Q];nlinarith [Real.pi_gt_three]
  have hQ0 : 0<Q := by linarith
  have hsum := hd q Q hQ
  rw [Real.rpow_one] at hsum
  have hpow : Q^(-(E+1))*Q=Q^(-E) := by
    calc
      _ = Q^(-(E+1))*Q^(1:ℝ) := by rw [Real.rpow_one]
      _ = Q^(-(E+1)+1) := (Real.rpow_add hQ0 _ _).symm
      _ = _ := by congr 1;ring
  unfold signed
  calc
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good Q,∑e : Signs,
        ‖∑k∈selected q T θ K v e σ,AdmissibleShortLargeURemainder.series χ T Δ M v e k σ‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v _ => norm_sum_le _ _))
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good Q,∑_e : Signs,
        C*‖AdmissibleShortHFullFamily.coefficient q v‖*Q^(-(E+1)) := by
      apply Finset.sum_le_sum
      intro v hv
      apply Finset.sum_le_sum
      intro e _
      exact hb q hq χ hχ T Δ K v e σ hT hΔ hDT hσ hv
        (selected q T θ K v e σ) (Finset.filter_subset ..)
        (fun k hk => (Finset.mem_filter.mp hk).2)
    _ = (8*C*Q^(-(E+1)))*(∑v∈AdmissibleShortDyadicWindow.good Q,‖AdmissibleShortHFullFamily.coefficient q v‖) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      norm_num
      ring
    _ ≤ (8*C*Q^(-(E+1)))*(D*Q) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 8*C*D*(Q^(-(E+1))*Q) := by ring
    _ = _ := by rw [hpow]

/-- Genuine original large-U compact H remainder, both spatial signs and both
carrier signs included, is arbitrarily power saving. -/
theorem exists_bound {Ap : ℝ}(hAp : 2≤Ap)(hprime : PrimeFieldCharacterSumBound Ap)
    (θ E : ℝ)(hθ : 0<θ)(M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ : ℝ)(K : ℕ),64*Real.pi≤T → 1≤Δ → Δ^2≤T →
    ‖value χ T Δ θ M K‖≤C*((q:ℝ)*T)^(-E) := by
  obtain ⟨C,hC,hb⟩ := exists_signed_bound hAp hprime θ E hθ M
  refine ⟨2*C,by positivity,?_⟩
  intro q iq hq χ hχ T Δ K hT hΔ hDT
  unfold value
  exact ((norm_add_le _ _).trans (add_le_add
    (hb q hq χ hχ T Δ K 1 hT hΔ hDT (by norm_num))
    (hb q hq χ hχ T Δ K (-1) hT hΔ hDT (by norm_num)))).trans_eq (by ring)

end DirichletWeylBound.AdmissibleShortLargeURemainderFamily
