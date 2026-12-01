module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPhysicalBranches

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortPhysicalActive
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortPhysicalBranches

/-- The surviving physical packets have all four centers at least one. -/
def Active (k : Index 4) : Prop := ∀i,0<k i

lemma scales_one_le {k : Index 4} (hk : Active k) (i : Fin 4) : 1≤scales k i := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (hk i)
  norm_num at h
  unfold scales
  linarith

lemma point_one_le (z : GlobalHSeries.Index) (i : Fin 4) : 1≤HSeriesMellin.point z i := by
  fin_cases i
  · change (1:ℝ)≤z.1.1.val;exact_mod_cast z.1.1.property
  · change (1:ℝ)≤z.1.2.val;exact_mod_cast z.1.2.property
  · change (1:ℝ)≤z.2.1.val;exact_mod_cast z.2.1.property
  · change (1:ℝ)≤z.2.2.val;exact_mod_cast z.2.2.property

/-- An inactive packet vanishes at every genuine H lattice point. Its continuous profile
need not vanish, so this removal is made before principal/nonprincipal projection. -/
lemma inactive_weight_zero {k : Index 4} (hk : ¬Active k) (z : GlobalHSeries.Index) :
    weight k (HSeriesMellin.point z)=0 := by
  classical
  obtain ⟨i,hi⟩ : ∃i,k i=0 := by simpa only [Active,not_forall,Nat.pos_iff_ne_zero,not_not] using hk
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hi]
  change DyadicPartition.window (2*HSeriesMellin.point z i/(2:ℝ)^0)=0
  simp only [pow_zero,div_one]
  exact DyadicPartition.window_zero_right (by linarith [point_one_le z i])

lemma inactive_term_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (P : Space 4→ℂ) {k : Index 4} (hk : ¬Active k) (z : GlobalHSeries.Index) :
    HSeriesMellin.weightedTerm χ w (packet P k) z=0 := by
  rw [PhysicalProfileExchange.term,inactive_weight_zero hk z]
  simp

lemma inactive_series_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool)
    (T Δ : ℝ) (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs) {k : Index 4} (hk : ¬Active k) :
    AdmissibleShortPhysicalSpectrum.series χ b T Δ M v e k=0 := by
  simp only [AdmissibleShortPhysicalSpectrum.series,AdmissibleShortPhysicalProfile.profile,
    inactive_term_zero χ (AdmissibleShortHProfile.twist q b e) _ hk,tsum_zero]

/-- Remove only exact zero-H packets from each physical branch. -/
def selected (q K : ℕ) (T E : ℝ) (v : DyadicTailSummation.Index) (B : Branch) : Finset (Index 4) := by
  classical
  exact (AdmissibleShortPhysicalBranches.selected q K T E v B).filter Active

lemma mem_selected {q K : ℕ} {T E : ℝ} {v : DyadicTailSummation.Index} {B : Branch} {k : Index 4} :
    k∈selected q K T E v B ↔ k∈packets 4 K ∧ branch q T E v k=B ∧ Active k := by
  classical
  simp [selected,AdmissibleShortPhysicalBranches.selected,and_assoc]

lemma sum_selected {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (T E Δ : ℝ) (M K : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (B : Branch) :
    (∑k∈selected q K T E v B,AdmissibleShortPhysicalSpectrum.series χ b T Δ M v e k)=
      ∑k∈AdmissibleShortPhysicalBranches.selected q K T E v B,AdmissibleShortPhysicalSpectrum.series χ b T Δ M v e k := by
  classical
  unfold selected
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro k hk hnot
  have hactive : ¬Active k := by simpa only [selected,Finset.mem_filter,hk,true_and] using hnot
  exact inactive_series_zero χ b T Δ M v e hactive

/-- Whole finiteNEW reconstruction with all active physical centers at least one. -/
lemma finite_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (b : Bool) (T E : ℝ) {Δ : ℝ} (hΔ : 0<Δ) (M K : ℕ) (hQ : 0≤(q:ℝ)*T)
    (hK : ∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K) :
    AdmissibleShortFiniteRestriction.finite χ b T Δ M=AdmissibleShortHFullFamily.zeroResidual χ b T Δ M+
      ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,∑B : Branch,∑k∈selected q K T E v B,
        AdmissibleShortPhysicalSpectrum.series χ b T Δ M v e k := by
  simp_rw [sum_selected]
  exact AdmissibleShortPhysicalBranches.finite_eq χ hχ b T E hΔ M K hQ hK

/-- Exact active-family identity with independent genuine contours, after zero-H removal. -/
lemma finite_spectral_eq {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (b : Bool) (T E : ℝ) {Δ : ℝ} (hΔ : 0<Δ) (M K : ℕ) (hQ : 0≤(q:ℝ)*T)
    (hK : ∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K)
    (c : Branch→ℝ) (hc : ∀B,0<c B) (hc1 : ∀B,c B<1/2)
    (τ : Branch→Fin 4→ℝ) (hτ : ∀B i,1/2<τ B i) :
    AdmissibleShortFiniteRestriction.finite χ b T Δ M=AdmissibleShortHFullFamily.zeroResidual χ b T Δ M+
      ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,∑B : Branch,∑k∈selected q K T E v B,
        ((2*π:ℝ)^4:ℂ)⁻¹*
          (PrincipalResidueBound.residueSum χ (AdmissibleShortPhysicalProfile.profile χ b T Δ M v e k) (c B)+
            ∫t : Space 4,verticalSpectrum (AdmissibleShortPhysicalProfile.profile χ b T Δ M v e k) (τ B) t*
              SignedHDual.nonprincipal χ (AdmissibleShortHProfile.twist q b e) (verticalLine (τ B) t)) := by
  rw [finite_eq χ hχ b T E hΔ M K hQ hK]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro B _
  apply Finset.sum_congr rfl
  intro k _
  exact AdmissibleShortPhysicalSpectrum.series_eq_residues hq χ hχ b T hΔ M v e k (hc B) (hc1 B) (τ B) (hτ B)

end DirichletWeylBound.AdmissibleShortPhysicalActive
