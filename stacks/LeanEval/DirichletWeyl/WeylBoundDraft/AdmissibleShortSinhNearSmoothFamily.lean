module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhOriginalRadiusPhysical
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearHProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearSmoothFamily
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortSinhPhysical AdmissibleShortSinhBroadPhysical AdmissibleShortBroadPhysicalMassBound
open AdmissibleShortSinhNearHProfile

/-- Literal smooth low-frequency sample of the original near term. -/
def low {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R L : ℝ)
    (v : DyadicTailSummation.Index) (e : Signs) (z : GlobalHSeries.Index) : ℂ :=
  SinhNearFrequencyMask.mask L (normalizedFrequency q v.2 e (HSeriesMellin.point z))*
    positivePiece χ T Δ ((v.1+1:ℕ):ℝ) R v.2 z.2.2 (octant e (HActualMellin.frequency z)) 0

/-- Smooth complementary sample; its bound is obtained pointwise before summation. -/
def high {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R L : ℝ)
    (v : DyadicTailSummation.Index) (e : Signs) (z : GlobalHSeries.Index) : ℂ :=
  (1-SinhNearFrequencyMask.mask L (normalizedFrequency q v.2 e (HSeriesMellin.point z)))*
    positivePiece χ T Δ ((v.1+1:ℕ):ℝ) R v.2 z.2.2 (octant e (HActualMellin.frequency z)) 0

lemma family_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R L : ℝ) (M : ℕ)
    (S : DyadicTailSummation.Index→Finset (Index 4)) :
    AdmissibleShortSinhBroadPhysical.familyPiece χ T Δ R M S 0=
      family q T M S (low χ T Δ R L)+family q T M S (high χ T Δ R L) := by
  rw [AdmissibleShortSinhBroadPhysical.familyPiece,←family_add]
  apply congrArg (family q T M S)
  funext v e z
  unfold low high
  ring

/-- Every finite original broad high-frequency family has arbitrary inverse-frequency
saving, with all conductor and cutoff losses explicit. -/
theorem exists_bound (N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R L : ℝ) (M K : ℕ),
      2≤(q:ℝ)*T → 1≤Δ → Δ≤T → 0<R → R≤T → 0<L → (8*Real.cosh (128*Real.pi))*R≤L →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      ‖family q T M (AdmissibleShortMinusResonance.middle q T K) (high χ T Δ R L)‖≤
        C*Δ*R/L^N*((q:ℝ)*T)^loss M := by
  classical
  obtain ⟨D,hD,hd⟩ := AdmissibleShortBroadPhysicalMassBound.exists_bound
  obtain ⟨A,hA,ha⟩ := AdmissibleShortSinhOriginalRadiusPhysical.exists_bound N
  refine ⟨D*A,by positivity,?_⟩
  intro q iq χ T Δ R L M K hQ hΔ hDT hR hRT hL hRL hK
  let S := AdmissibleShortMinusResonance.middle q T K
  have hS (v : DyadicTailSummation.Index) : S v⊆packets 4 K := Finset.filter_subset _ _
  have hb := hd q T M K S (high χ T Δ R L) (A*Δ*R/L^N) hQ (by positivity) hS hK
    (fun v hv e z hz hm=>by
      let : NeZero z.2.2.val := ⟨z.2.2.ne_zero⟩
      unfold high
      by_cases hf : 1-SinhNearFrequencyMask.mask L (normalizedFrequency q v.2 e (HSeriesMellin.point z))=0
      · rw [hf,zero_mul,norm_zero];positivity
      · have hlarge := SinhNearFrequencyMask.exists_large_of_complement_ne_zero hL hf
        have hlarge' : ∃i,L≤|((octant e (HActualMellin.frequency z)) i:ℝ)*DyadicPoisson.scales v.2 i/((q*z.2.2.val:ℕ):ℝ)| := by
          simpa only [normalizedFrequency,realFrequency_point,HActualMellin.modulus_point,Nat.cast_mul] using hlarge
        rw [norm_mul]
        apply (mul_le_of_le_one_left (norm_nonneg _) (SinhNearFrequencyMask.norm_complement_le_one _ _)).trans
        exact ha χ T Δ ((v.1+1:ℕ):ℝ) R L v.2 (octant e (HActualMellin.frequency z))
          hΔ hDT (by positivity) hR hL (middle_argument T M K v z hm).1 hRT hlarge' hRL)
  exact hb.trans_eq (by ring)
/-- The genuine broad high-frequency nearzero family is arbitrarily small in Q=qT.
The low-frequency family in family_eq remains unchanged and still needs its Mellin bound. -/
theorem exists_power_bound (a B : ℝ) (ha : 0<a) (M : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R : ℝ) (K : ℕ),
      2≤(q:ℝ)*T → 1≤Δ → Δ≤T → 0<R → R≤T →
      R≤((q:ℝ)*T)^a →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      ‖family q T M (AdmissibleShortMinusResonance.middle q T K)
        (high χ T Δ R ((8*Real.cosh (128*Real.pi))*((q:ℝ)*T)^a))‖≤C*((q:ℝ)*T)^(-B) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((loss M+B+2)/a)
  obtain ⟨C,hC,hb⟩ := exists_bound N
  refine ⟨C,hC,?_⟩
  intro q iq χ T Δ R K hQ hΔ hDT hR hRT hRL hK
  let Q : ℝ := (q:ℝ)*T
  have hQ0 : 0<Q := by dsimp [Q];linarith
  have hQ1 : 1≤Q := by dsimp [Q];linarith
  have hT : 0<T := by linarith
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hTQ : T≤Q := by dsimp [Q];nlinarith
  have hRQ : R≤Q := hRT.trans hTQ
  have hDQ : Δ≤Q := hDT.trans hTQ
  have hexp : loss M+2-a*(N:ℝ)≤-B := by
    have hn := (div_lt_iff₀ ha).mp hN
    nlinarith
  have hp : (Q^a)^N=Q^(a*(N:ℝ)) := by rw [←Real.rpow_natCast,←Real.rpow_mul hQ0.le]
  have hD : 0≤8*Real.cosh (128*Real.pi) := by positivity
  have hden : Q^a≤(8*Real.cosh (128*Real.pi))*Q^a :=
    le_mul_of_one_le_left (Real.rpow_nonneg hQ0.le _) SinhNearOriginalRadius.threshold_one_le
  have hh := hb q χ T Δ R ((8*Real.cosh (128*Real.pi))*Q^a) M K hQ hΔ hDT hR hRT
    (by positivity) (mul_le_mul_of_nonneg_left hRL hD) hK
  apply hh.trans
  calc
    _ ≤ C*Q*Q/(Q^a)^N*Q^loss M := by gcongr
    _ = C*Q^(loss M+2-a*(N:ℝ)) := by
      rw [hp,div_eq_mul_inv,←Real.rpow_neg hQ0.le]
      have he : Q*Q=Q^(2:ℝ) := by rw [Real.rpow_two];ring
      calc
        _ = C*((Q*Q)*(Q^(-(a*(N:ℝ)))*Q^loss M)) := by ring
        _ = _ := by rw [he,←Real.rpow_add hQ0,←Real.rpow_add hQ0];congr 2;ring
    _ ≤ C*Q^(-B) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ1 hexp) hC.le
end DirichletWeylBound.AdmissibleShortSinhNearSmoothFamily
