module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCuspModes
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCentralContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinCuspDecay

open Complex EisensteinCuspModes EisensteinSpatialKernel FourierBesselSpatialJets
open EisensteinFrequencyAmplitude EisensteinContinuedLaplacian EisensteinNonzeroContinuation
open EisensteinCriticalLine EisensteinCriticalDomain EisensteinBareFourier
open EisensteinCentralRegularization EisensteinCentralContinuation EisensteinCoefficientUniform
open scoped Topology

/-- Polynomially bounded coefficients inherit a uniform full-cusp bound from the actual modes. -/
theorem cusp_series_bound {K : Set ℂ} (hK : IsCompact K) {A : ℤ → ℂ → ℂ}
    {D : ℝ} (hD : 0 ≤ D) {k : ℕ}
    (hA : ∀ n : ℤ, n ≠ 0 → ∀ s∈K, ‖A n s‖ ≤ D*|(n : ℝ)|^k)
    {Y : ℝ} (hY : 0 < Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s∈K, ∀ p : Plane, Y ≤ p.2 → ∀ j : Fin 6,
      Summable (fun n : ℤ => if n=0 then (0 : ℂ) else A n s*modeJet n (s-1/2) j p) ∧
      ‖∑' n : ℤ, if n=0 then (0 : ℂ) else A n s*modeJet n (s-1/2) j p‖ ≤
        C*Real.exp (-Real.pi*p.2/4) := by
  obtain ⟨R,hR⟩ := hK.bddAbove_image (show ContinuousOn (fun s : ℂ => |(s-1/2).re|) K by fun_prop)
  obtain ⟨B,hB,hmode⟩ := cusp_mode_jets hY R
  let M : ℤ → ℝ := fun n => D*B*|(n : ℝ)|^(k+4)*Real.exp (-(Real.pi*Y/2)*|(n : ℝ)|)
  have hM : Summable M := by
    simpa only [M,mul_assoc] using (BesselKFourierDecay.summable_int_pow_mul_exp (k+4)
      (by positivity : 0 < Real.pi*Y/2)).mul_left (D*B)
  have hM0 : ∀ n, 0 ≤ M n := by intro n; dsimp [M]; positivity
  refine ⟨∑' n, M n,tsum_nonneg hM0,?_⟩
  intro s hs p hp j
  have hb : ∀ n : ℤ, ‖if n=0 then (0 : ℂ) else A n s*modeJet n (s-1/2) j p‖ ≤
      M n*Real.exp (-Real.pi*p.2/4) := by
    intro n
    by_cases hn : n=0
    · simp only [hn,ite_true,norm_zero]
      positivity
    · simp only [ite_eq_right hn,norm_mul]
      calc
        _ ≤ (D*|(n : ℝ)|^k)*(B*|(n : ℝ)|^4*Real.exp (-(Real.pi*Y/2)*|(n : ℝ)|)*Real.exp (-Real.pi*p.2/4)) :=
          mul_le_mul (hA n hn s hs) (hmode n hn (s-1/2) (hR ⟨s,hs,rfl⟩) p hp j)
            (norm_nonneg _) (by positivity)
        _ = _ := by dsimp [M]; rw [pow_add]; ring
  have hsum := (hM.mul_right (Real.exp (-Real.pi*p.2/4))).of_norm_bounded hb
  refine ⟨hsum,?_⟩
  calc
    _ ≤ ∑' n, ‖if n=0 then (0 : ℂ) else A n s*modeJet n (s-1/2) j p‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n, M n*Real.exp (-Real.pi*p.2/4) :=
      hsum.norm.tsum_le_tsum hb (hM.mul_right _)
    _ = _ := tsum_mul_right

/-- The genuine continued Fourier tail and all its real jets decay uniformly on the high cusp. -/
theorem cusp_sumJet_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ goodDomain χ) {Y : ℝ} (hY : 0 < Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s∈K, ∀ p : Plane, Y ≤ p.2 → ∀ j : Fin 6,
      ‖sumJet χ s j p‖ ≤ C*Real.exp (-Real.pi*p.2/4) := by
  obtain ⟨D,hD,k,hA⟩ := compact_amplitude_bound χ hK ((continuousOn_prefactor_good χ).mono hKs)
  obtain ⟨C,hC,h⟩ := cusp_series_bound hK hD hA hY
  exact ⟨C,hC,fun s hs p hp j => (h s hs p hp j).2⟩

/-- In particular the actual value and actual y derivative have one integrable cusp majorant. -/
theorem cusp_nonzeroPart_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ goodDomain χ) {Y : ℝ} (hY : 0 < Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s∈K, ∀ x y : ℝ, Y ≤ y →
      ‖nonzeroPart χ s (x,y)‖ ≤ C*Real.exp (-Real.pi*y/4) ∧
      ‖deriv (fun y => nonzeroPart χ s (x,y)) y‖ ≤ C*Real.exp (-Real.pi*y/4) := by
  obtain ⟨C,hC,h⟩ := cusp_sumJet_bound χ hK hKs hY
  refine ⟨C,hC,?_⟩
  intro s hs x y hy
  rw [nonzeroPart_eq_sumJet χ s (x,y) (hY.trans_le hy),partial_y χ s x y (hY.trans_le hy)]
  exact ⟨h s hs (x,y) hy 0,h s hs (x,y) hy 2⟩

/-- The literal quadratic constant term, with its analytically regularized coefficient. -/
def centralConstant (q : ℕ) [NeZero q] (s : ℂ) (y : ℝ) : ℂ :=
  (y : ℂ)^s+centralScattering q s*(y : ℂ)^(1-s)

def centralTail {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (p : Plane) : ℂ :=
  centralPrefactor q s*barePart χ s p

theorem centralE_sub_constant {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (p : Plane) :
    centralE χ s p-centralConstant q s p.2 = centralTail χ s p := by
  unfold centralE centralConstant centralTail
  ring

theorem continuedE_sub_constant {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (p : Plane) :
    EisensteinContinuation.continuedE χ s p-EisensteinContinuation.constantTerm χ s p.2 = nonzeroPart χ s p := by
  unfold EisensteinContinuation.continuedE
  ring

theorem centralTail_eq_tsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (p : Plane) :
    centralTail χ s p = ∑' n, centralJet χ n s 0 p := by
  exact (tsum_mul_left).symm

theorem centralJet_eq_termJet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ^2=1) {s : ℂ} (hs : s ≠ 1/2) (n : ℤ) (j : Fin 6) (p : Plane) :
    centralJet χ n s j p = EisensteinFourierJetBounds.termJet χ n s j p := by
  by_cases hn : n=0
  · simp [centralJet,bareJet,EisensteinFourierJetBounds.termJet,hn]
  · rw [centralJet,centralPrefactor_eq χ hχ hs]
    simp only [bareJet,EisensteinFourierJetBounds.termJet,ite_eq_right hn]
    unfold amplitude bareAmplitude
    ring

theorem centralTail_eq_nonzeroPart {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ^2=1) {s : ℂ} (hs : s ≠ 1/2) {p : Plane} (hp : 0 < p.2) :
    centralTail χ s p = nonzeroPart χ s p := by
  rw [centralTail,centralPrefactor_eq χ hχ hs,nonzeroPart_eq_prefactor_mul χ s hp]

/-- The regularized tail has an actual y derivative, including the vanishing central value. -/
theorem centralTail_partial_y {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ^2=1) (s : ℂ) (x y : ℝ) (hy : 0 < y) :
    deriv (fun y => centralTail χ s (x,y)) y = ∑' n, centralJet χ n s 2 (x,y) := by
  by_cases hs : s=1/2
  · subst s
    simp only [centralTail,centralJet,centralPrefactor_half,zero_mul,tsum_zero]
    exact deriv_const _ _
  · have he : (fun y => centralTail χ s (x,y)) =ᶠ[nhds y] (fun y => nonzeroPart χ s (x,y)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
      exact centralTail_eq_nonzeroPart χ hχ hs hz
    rw [he.deriv_eq,partial_y χ s x y hy]
    apply tsum_congr
    intro n
    exact (centralJet_eq_termJet χ hχ hs n 2 (x,y)).symm

/-- The central regularizer has compact scalar bounds, hence its genuine jets share cusp decay. -/
theorem cusp_centralJet_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ centralDomain q) {Y : ℝ} (hY : 0 < Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s∈K, ∀ p : Plane, Y ≤ p.2 → ∀ j : Fin 6,
      Summable (fun n => centralJet χ n s j p) ∧
      ‖∑' n, centralJet χ n s j p‖ ≤ C*Real.exp (-Real.pi*p.2/4) := by
  obtain ⟨D,hD,k,hA⟩ := compact_bareAmplitude_bound χ hK
  obtain ⟨B,hB⟩ := hK.bddAbove_image (show ContinuousOn (fun s => ‖centralPrefactor q s‖) K from
    fun s hs => (differentiableAt_centralPrefactor (hKs hs)).continuousAt.norm.continuousWithinAt)
  have hA' : ∀ n : ℤ, n ≠ 0 → ∀ s∈K,
      ‖centralPrefactor q s*bareAmplitude χ n s‖ ≤ (max B 1*D)*|(n : ℝ)|^k := by
    intro n hn s hs
    rw [norm_mul]
    calc
      _ ≤ max B 1*(D*|(n : ℝ)|^k) :=
        mul_le_mul ((hB ⟨s,hs,rfl⟩).trans (le_max_left _ _)) (hA n hn s hs) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨C,hC,h⟩ := cusp_series_bound hK (by positivity : 0 ≤ max B 1*D) hA' hY
  refine ⟨C,hC,?_⟩
  intro s hs p hp j
  have he : (fun n => centralJet χ n s j p) = (fun n => if n=0 then (0 : ℂ) else
      (centralPrefactor q s*bareAmplitude χ n s)*modeJet n (s-1/2) j p) := by
    funext n
    by_cases hn : n=0 <;> simp [centralJet,bareJet,hn,mul_assoc]
  rw [he]
  exact h s hs p hp j

theorem cusp_centralTail_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ^2=1) {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ centralDomain q) {Y : ℝ} (hY : 0 < Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s∈K, ∀ x y : ℝ, Y ≤ y →
      ‖centralTail χ s (x,y)‖ ≤ C*Real.exp (-Real.pi*y/4) ∧
      ‖deriv (fun y => centralTail χ s (x,y)) y‖ ≤ C*Real.exp (-Real.pi*y/4) := by
  obtain ⟨C,hC,h⟩ := cusp_centralJet_bound χ hK hKs hY
  refine ⟨C,hC,?_⟩
  intro s hs x y hy
  rw [centralTail_eq_tsum,centralTail_partial_y χ hχ s x y (hY.trans_le hy)]
  exact ⟨(h s hs (x,y) hy 0).2,(h s hs (x,y) hy 2).2⟩

end DirichletWeylBound.EisensteinCuspDecay
