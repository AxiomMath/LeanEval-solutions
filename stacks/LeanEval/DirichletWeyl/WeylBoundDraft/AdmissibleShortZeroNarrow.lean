module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroBroad
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroOutside

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortZeroNarrow
open Real MeasureTheory HOctantPoisson DyadicTailSummation AdmissibleShortDyadicWindow DyadicPoisson
open scoped FourierTransform
attribute [local instance] Classical.propDecidable

/-- The actual retained dyadic family with a smaller positive AFE loss. -/
def indices (Q ρ : ℝ) : Finset Index := (good Q).filter (fun v=>¬DyadicTailMajorant.bad Q ρ v)

def family {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ ρ : ℝ)
    (s : Index → Finset ℕ+) (S : Finset Frequency) : ℂ :=
  ∑v∈indices ((q:ℝ)*T) ρ,AdmissibleShortHFullFamily.coefficient q v*
    AdmissibleShortZeroFinite.finite χ b T Δ ((v.1+1:ℕ):ℝ) v.2 (s v) S

/-- All removed coarse-window dyadics remain in an explicit selected-modulus remainder. -/
def badPart {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ ρ : ℝ)
    (s : Index → Finset ℕ+) (S : Finset Frequency) : ℂ :=
  ∑v∈(good ((q:ℝ)*T)).filter (DyadicTailMajorant.bad ((q:ℝ)*T) ρ),
    AdmissibleShortHFullFamily.coefficient q v*AdmissibleShortZeroFinite.finite χ b T Δ ((v.1+1:ℕ):ℝ) v.2 (s v) S

lemma decomposition {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ ρ : ℝ)
    (s : Index → Finset ℕ+) (S : Finset Frequency) :
    AdmissibleShortZeroFamily.family χ b T Δ s S=family χ b T Δ ρ s S+badPart χ b T Δ ρ s S := by
  unfold AdmissibleShortZeroFamily.family family badPart indices
  simpa only [not_not] using (Finset.sum_filter_add_sum_filter_not (good ((q:ℝ)*T))
    (fun v=>¬DyadicTailMajorant.bad ((q:ℝ)*T) ρ v)
    (fun v=>AdmissibleShortHFullFamily.coefficient q v*AdmissibleShortZeroFinite.finite χ b T Δ ((v.1+1:ℕ):ℝ) v.2 (s v) S)).symm

/-- The pair range is deduced from the actual narrower AFE predicate, not the coarse good box. -/
lemma pair_bound {q : ℕ} {T ε : ℝ} (hQ : 0<(q:ℝ)*T) {v : Index}
    (hv : v∈indices ((q:ℝ)*T) (2*ε)) :
    scales v.2 1*scales v.2 2≤(q:ℝ)^2*T^2*(((q:ℝ)*T)^ε)^2 := by
  have hn := (Finset.mem_filter.mp hv).2
  have h : ((v.1+1:ℕ):ℝ)^2*scales v.2 1*scales v.2 2≤((q:ℝ)*T)^(2+2*ε) := by
    have hh := (not_or.mp hn).2
    simpa [DyadicTailMajorant.bad,DyadicTailDecay.outside,scales,DyadicPoisson.indices] using hh
  have hd : (1:ℝ)≤((v.1+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le v.1)
  have hd2 : (1:ℝ)≤((v.1+1:ℕ):ℝ)^2 := by nlinarith
  have hm : 0≤scales v.2 1*scales v.2 2 := mul_nonneg (scales_pos _ _).le (scales_pos _ _).le
  calc
    _ ≤ ((v.1+1:ℕ):ℝ)^2*scales v.2 1*scales v.2 2 := by nlinarith
    _ ≤ ((q:ℝ)*T)^(2+2*ε) := h
    _ = _ := by
      rw [Real.rpow_add hQ,Real.rpow_two,show 2*ε=ε*2 by ring,Real.rpow_mul hQ.le,Real.rpow_two]
      ring

/-- The real newtest Fourier bound feeds the entire constant resonance band on the narrow
AFE range. No Fourier estimate or principal-residual bound remains as a premise. -/
theorem exists_bound (ε : ℝ) (hε : 0<ε) :
    ∃K : ℝ,0<K ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀(b : Bool) (T Δ : ℝ) (M : ℕ),
      32≤T → 1≤Δ → Δ≤T → 2≤(q:ℝ)*T → ∀S : Finset Frequency,
      ‖family χ b T Δ (2*ε) (AdmissibleShortZeroOutside.selected q T M) S‖≤
        K*(q:ℝ)^ε*((q:ℝ)*T)^ε*Δ*T*(((q:ℝ)*T)^ε)^4*(q.divisors.card:ℝ)^2 := by
  obtain ⟨A,hA,ha⟩ := AdmissibleShortZeroBroad.exists_bound ε hε
  obtain ⟨B,hB,hb⟩ := AdmissibleShortZeroFourier.exists_bound (1/(16*Real.pi)) (by positivity)
  obtain ⟨J,hJ,hj⟩ := AdmissibleShortOuterMass.exists_weighted_bound ε hε
  refine ⟨A*B*J,by positivity,?_⟩
  intro q _ hq χ hχ b T Δ M hT hΔ hDT hQ S
  have hQ0 : 0<(q:ℝ)*T := by linarith
  have hD : 1≤((q:ℝ)*T)^ε := Real.one_le_rpow (by linarith) hε.le
  let W := A*B*(q:ℝ)^ε*Δ*T*(((q:ℝ)*T)^ε)^4*(q.divisors.card:ℝ)^2
  have hW : 0≤W := by dsimp [W];positivity
  have hpoint (v : Index) (hv : v∈indices ((q:ℝ)*T) (2*ε)) :
      ‖AdmissibleShortZeroFinite.finite χ b T Δ ((v.1+1:ℕ):ℝ) v.2
        (AdmissibleShortZeroOutside.selected q T M v) S‖≤W := by
    apply ha q hq χ hχ b T Δ _ v.2 _ S (scales v.2) (fun _=>1) B (((q:ℝ)*T)^ε)
      (fun i=>one_le_pow₀ (by norm_num : (1:ℝ)≤2)) hT hD (by linarith) hB.le (pair_bound hQ0 hv) ?_ ?_ ?_
    · intro r hr
      have h := (Finset.mem_filter.mp hr).2
      simpa only [NormalizedMinusEstimate.argumentScale,NormalizedMinusEstimate.volumeScale,Nat.cast_mul] using h
    · intro r hr
      exact ⟨by norm_num,hD⟩
    · intro r hr m hm
      have hc : (0:ℝ)<(q*r.val:ℕ) := by exact_mod_cast Nat.mul_pos (NeZero.pos q) r.pos
      have hx := (Finset.mem_filter.mp hr).2.1
      have hx' : 1/(16*Real.pi)*T≤NormalizedMinusEstimate.argumentScale v.2 ((q*r.val:ℕ):ℝ) := by
        simpa only [one_div,mul_comm,div_eq_mul_inv,one_mul] using hx
      have hh := hb q χ T Δ ((v.1+1:ℕ):ℝ) ((q*r.val:ℕ):ℝ) v.2
        (by linarith) hΔ hDT (by positivity) hc hx' m hm b
      simpa only [mul_one,Nat.cast_mul] using hh
  have hmass : (∑v∈indices ((q:ℝ)*T) (2*ε),‖AdmissibleShortHFullFamily.coefficient q v‖)≤
      J*((q:ℝ)*T)^ε := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (by intros;positivity)).trans
    exact hj q ((q:ℝ)*T) hQ
  calc
    _ ≤ ∑v∈indices ((q:ℝ)*T) (2*ε),‖AdmissibleShortHFullFamily.coefficient q v‖*W := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro v hv
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hpoint v hv) (norm_nonneg _)
    _ = (∑v∈indices ((q:ℝ)*T) (2*ε),‖AdmissibleShortHFullFamily.coefficient q v‖)*W := by rw [Finset.sum_mul]
    _ ≤ (J*((q:ℝ)*T)^ε)*W := mul_le_mul_of_nonneg_right hmass hW
    _ = _ := by dsimp [W];ring

end DirichletWeylBound.AdmissibleShortZeroNarrow
