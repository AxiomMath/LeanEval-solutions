module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroOutsideFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroOutsideCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.HighHeightDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory
namespace DirichletWeylBound.AdmissibleShortZeroOutside
open HOctantPoisson AdmissibleShortDyadicWindow AdmissibleShortHFullFamily
open DyadicPoisson NormalizedMinusEstimate TriplePhaseFourier
open scoped FourierTransform

/-- The actual retained moduli whose physical transform lies in the complete resonance shell. -/
def selected (q : ℕ) (T : ℝ) (M : ℕ) (v : DyadicTailSummation.Index) : Finset ℕ+ := by
  classical
  exact (PositiveFourReindex.initial (modulusCutoff q T M)).filter
    (fun r=>T/(16*Real.pi)≤argumentScale v.2 ((q*r.val:ℕ):ℝ) ∧ argumentScale v.2 ((q*r.val:ℕ):ℝ)≤4*T)

lemma selected_subset (q : ℕ) (T : ℝ) (M : ℕ) (v : DyadicTailSummation.Index) :
    selected q T M v⊆PositiveFourReindex.initial (modulusCutoff q T M) := Finset.filter_subset _ _

lemma complement_geometry (q : ℕ) (T : ℝ) (M : ℕ) (v : DyadicTailSummation.Index) (r : ℕ+)
    (hr : r∈PositiveFourReindex.initial (modulusCutoff q T M)\selected q T M v) :
    argumentScale v.2 ((q*r.val:ℕ):ℝ)<T/(16*Real.pi) ∨ 4*T<argumentScale v.2 ((q*r.val:ℕ):ℝ) := by
  have hi := (Finset.mem_sdiff.mp hr).1
  have hn := (Finset.mem_sdiff.mp hr).2
  simp only [selected,Finset.mem_filter,hi,true_and,not_and_or,not_le] at hn
  exact hn

/-- Crude complete-sum control suffices for rapidly decaying complementary kernels. -/
lemma finite_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ d : ℝ)
    (n : DyadicSeries.Scale) (s : Finset ℕ+) (S : Finset Frequency) {E : ℝ} (hE : 0≤E)
    (hf : ∀r∈s,∀m : Frequency,(∃i,m i=0) →
      ‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d ((q*r.val:ℕ):ℝ) n b)
        (MultidimensionalPoisson.latticePoint 3 (((q*r.val:ℕ):ℝ)⁻¹) m)‖≤E) :
    ‖AdmissibleShortZeroFinite.finite χ b T Δ d n s S‖≤(s.card:ℝ)*(S.card:ℝ)*E := by
  classical
  have hb (r : ℕ+) (hr : r∈s) (m : Frequency) :
      ‖zeroPart (AdmissibleShortDyadicPoisson.positiveTerm χ T Δ d n b r) m‖≤E := by
    unfold zeroPart
    split_ifs with hm
    · simpa only [norm_zero] using hE
    · have hm' : ∃i,m i=0 := by simpa only [not_forall,not_not] using hm
      let : NeZero r.val := ⟨r.ne_zero⟩
      exact (AdmissibleShortCompleteSumBound.norm_term_le χ T Δ d n b m).trans (hf r hr m hm')
  calc
    _ ≤ ∑r∈s,∑m∈S,‖zeroPart (AdmissibleShortDyadicPoisson.positiveTerm χ T Δ d n b r) m‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _=>norm_sum_le _ _))
    _ ≤ ∑r∈s,∑_m∈S,E := Finset.sum_le_sum (fun r hr=>Finset.sum_le_sum (fun m _=>hb r hr m))
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul];ring

/-- An explicit polynomial absorbs all literal finite-cutoff cardinalities and dyadic volumes. -/
def order (M : ℕ) : ℕ := ShortModulusScalar.cutoffExponent M+3*AdmissibleShortFiniteRestriction.frequencyExponent M+10

/-- Every actual complementary zero term is retained and bounded, including d and dyadic summation. -/
theorem exists_polynomial_bound (δ : ℝ) (hδ : 0<δ) (k M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),
      1≤T → 2≤(q:ℝ)*T → T^δ≤Δ → Δ^2≤T → ∀b : Bool,
      ‖AdmissibleShortZeroFamily.outside χ b T Δ M (selected q T M)‖≤C*((q:ℝ)*T)^order M*T^(-(k:ℝ)) := by
  obtain ⟨A,hA,ha⟩ := AdmissibleShortZeroOutsideFourier.exists_bound δ hδ k
  obtain ⟨D,hD,hd⟩ := AdmissibleShortOuterMass.exists_weighted_bound 1 (by norm_num)
  refine ⟨27*A*D,by positivity,?_⟩
  intro q inst χ T Δ hT hQ hΔ hDT b
  let Q : ℝ := (q:ℝ)*T
  let E : ℝ := A*Q^9*T^(-(k:ℝ))
  have hE : 0≤E := by dsimp [E,Q];positivity
  let S := FrequencyLatticeTail.box (frequencyCutoff q T M:ℝ)
  let s := fun v=>PositiveFourReindex.initial (modulusCutoff q T M)\selected q T M v
  have hf (v : DyadicTailSummation.Index) (hv : v∈good Q) :
      ‖AdmissibleShortZeroFinite.finite χ b T Δ ((v.1+1:ℕ):ℝ) v.2 (s v) S‖≤
        ((PositiveFourReindex.initial (modulusCutoff q T M)).card:ℝ)*(S.card:ℝ)*E := by
    refine (finite_bound χ b T Δ _ _ _ _ hE ?_).trans ?_
    · intro r hr m hm
      have hc : (0:ℝ)<(q*r.val:ℕ) := by exact_mod_cast Nat.mul_pos (NeZero.pos q) r.pos
      have hm' : ∃i,(m i:ℝ)=0 := by obtain ⟨i,hi⟩:=hm;exact ⟨i,by exact_mod_cast hi⟩
      have he : frequency ((q*r.val:ℕ):ℝ) (fun i=>(m i:ℝ))=
          MultidimensionalPoisson.latticePoint 3 (((q*r.val:ℕ):ℝ)⁻¹) m := by
        ext i
        change (m i:ℝ)/((q*r.val:ℕ):ℝ)=(((q*r.val:ℕ):ℝ)⁻¹)*(m i:ℝ)
        ring
      have hb := ha q χ T Δ ((v.1+1:ℕ):ℝ) ((q*r.val:ℕ):ℝ) v.2 (fun i=>(m i:ℝ))
        hT hΔ hDT (by positivity) hc hm' (complement_geometry q T M v r hr) b
      rw [he] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (AdmissibleShortZeroOutsideCount.sqrt_volume_le hQ hv) hA.le) (by positivity))
    · have hs : ((s v).card:ℝ)≤((PositiveFourReindex.initial (modulusCutoff q T M)).card:ℝ) := by
        exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset : s v⊆_))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity)) hE
  have hmass : (∑v∈good Q,‖coefficient q v‖)≤D*Q := by
    simpa only [Real.rpow_one] using hd q Q hQ
  have hcount := AdmissibleShortZeroOutsideCount.cutoff_mass q hT M
  calc
    _ ≤ ∑v∈good Q,‖coefficient q v‖*
        (((PositiveFourReindex.initial (modulusCutoff q T M)).card:ℝ)*(S.card:ℝ)*E) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro v hv
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hf v hv) (norm_nonneg _)
    _ = (∑v∈good Q,‖coefficient q v‖)*
        (((PositiveFourReindex.initial (modulusCutoff q T M)).card:ℝ)*(S.card:ℝ)*E) := by rw [Finset.sum_mul]
    _ ≤ (D*Q)*((27*Q^(ShortModulusScalar.cutoffExponent M+3*AdmissibleShortFiniteRestriction.frequencyExponent M))*E) := by
      apply mul_le_mul hmass _ (by positivity) (by dsimp [Q];positivity)
      exact mul_le_mul_of_nonneg_right hcount hE
    _ = _ := by dsimp [E,order];rw [pow_add];ring

/-- Arbitrary saving for the literal entire outside-shell zero family above the actual high-height threshold. -/
theorem exists_bound (δ ε : ℝ) (hδ : 0<δ) (hε : 0<ε) (M : ℕ) (A : ℝ) (hA : 0≤A) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),
      1≤T → 2≤(q:ℝ)*T → (q:ℝ)^δ≤T → T^ε≤Δ → Δ^2≤T → ∀b : Bool,
      ‖AdmissibleShortZeroFamily.outside χ b T Δ M (selected q T M)‖≤C*((q:ℝ)*T)^(-A) := by
  obtain ⟨k,hk⟩ := HighHeightDecay.exists_order hδ (by norm_num : (0:ℝ)<1)
    (order M) (order M) A (by positivity) hA
  obtain ⟨C,hC,hc⟩ := exists_polynomial_bound ε hε k M
  refine ⟨C,hC,?_⟩
  intro q inst χ T Δ hT hQ hcut hΔ hDT b
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hp := hk q T hq hT hcut
  simp only [Real.rpow_one,Real.rpow_natCast] at hp
  rw [←mul_pow] at hp
  calc
    _ ≤ C*((q:ℝ)*T)^order M*T^(-(k:ℝ)) := hc q χ T Δ hT hQ hΔ hDT b
    _ = C*(((q:ℝ)*T)^order M*T^(-(k:ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hC.le

end DirichletWeylBound.AdmissibleShortZeroOutside
