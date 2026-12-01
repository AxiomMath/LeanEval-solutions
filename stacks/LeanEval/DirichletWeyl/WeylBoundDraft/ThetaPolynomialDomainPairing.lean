module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaDomainPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ThetaPolynomialDomainPairing
open UpperHalfPlane Matrix Set Filter MeasureTheory HyperbolicQuotient CuspCompactCore
open TernaryThetaPrincipalDomain TernaryThetaDomainPairing
open TernaryThetaCuspPairing (height_bounds polynomial_exp_bound)
open scoped MatrixGroups Topology

/-- Uniform target-compact polynomial growth on each actual original integral cusp tile. -/
def Growth (k : ℕ) (Θ : ℍ→ℍ→ℂ) : Prop := ∀σ : SL(2,ℤ),∀δ : ℝ,0<δ → ∀H : ℝ,
  ∃C : ℝ,0≤C ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀τ : ℍ,δ≤τ.im → τ.im≤H →
    ‖Θ (σ • z) τ‖≤C*z.im^k

def pairing (F : ℍ→ℂ) (Θ : ℍ→ℍ→ℂ) (z τ : ℍ) : ℂ := star (F z)*Θ z τ

lemma continuous_pairing (F : ℍ→ℂ) (Θ : ℍ→ℍ→ℂ) (hF : Continuous F)
    (hΘ : Continuous (fun p : ℍ×ℍ=>Θ p.1 p.2)) :
    Continuous (fun p : ℍ×ℍ=>pairing F Θ p.1 p.2) :=
  (hF.comp continuous_fst).star.mul hΘ

lemma tile_bound (F : ℍ→ℂ) (Θ : ℍ→ℍ→ℂ) (hF : Continuous F)
    (hΘ : Continuous (fun p : ℍ×ℍ=>Θ p.1 p.2)) {k : ℕ} (hg : Growth k Θ)
    (σ : SL(2,ℤ)) {A b Y : ℝ} (hA : 0≤A) (hb : 0<b)
    (hd : ∀z : ℍ,Y≤z.im → ‖F (σ • z)‖≤A*Real.exp (-b*z.im))
    {K : Set ℍ} (hK : IsCompact K) :
    ∃B : ℝ,0≤B ∧ ∀z∈ModularGroup.fd,∀τ∈K,‖pairing F Θ (σ • z) τ‖≤B := by
  by_cases hne : K.Nonempty
  · obtain ⟨δ,hδ,U,hτ⟩ := height_bounds hK hne
    obtain ⟨C,hC,hθ⟩ := hg σ δ hδ U
    let H := max 1 Y
    have hcont : Continuous (fun p : ℍ×ℍ=>pairing F Θ (σ • p.1) p.2) := by
      apply (continuous_pairing F Θ hF hΘ).comp (f:=fun p : ℍ×ℍ=>(σ • p.1,p.2))
      simp_rw [←TernaryThetaInvariant.realMatrix_smul]
      exact ((continuous_const_smul (TernaryThetaInvariant.realMatrix σ)).comp continuous_fst).prodMk continuous_snd
    obtain ⟨D,hD⟩ := (((truncated_compact H).prod hK).image hcont.norm).bddAbove
    let B := max D 0+A*C*(k.factorial:ℝ)/b^k
    refine ⟨B,by dsimp [B];positivity,?_⟩
    intro z hz τ hτK
    by_cases hzH : z.im≤H
    · have hd' := hD ⟨(z,τ),⟨⟨hz,hzH⟩,hτK⟩,rfl⟩
      apply hd'.trans
      dsimp [B]
      exact (le_max_left D 0).trans (le_add_of_nonneg_right (by positivity))
    · have hy : 1≤z.im := (le_max_left 1 Y).trans (le_of_lt (lt_of_not_ge hzH))
      have hY : Y≤z.im := (le_max_right 1 Y).trans (le_of_lt (lt_of_not_ge hzH))
      simp only [pairing,norm_mul,norm_star]
      have ht := hθ z hz.2 hy τ (hτ τ hτK).1 (hτ τ hτK).2
      calc
        _ ≤ (A*Real.exp (-b*z.im))*(C*z.im^k) :=
          mul_le_mul (hd z hY) ht (norm_nonneg _) (by positivity)
        _ = (A*C)*(z.im^k*Real.exp (-b*z.im)) := by ring
        _ ≤ (A*C)*((k.factorial:ℝ)/b^k) :=
          mul_le_mul_of_nonneg_left (polynomial_exp_bound hb k z.im_pos.le) (mul_nonneg hA hC)
        _ = A*C*(k.factorial:ℝ)/b^k := by ring
        _ ≤ B := le_add_of_nonneg_left (le_max_right D 0)
  · exact ⟨0,le_rfl,fun _ _ τ hτ=>False.elim (hne ⟨τ,hτ⟩)⟩

lemma domain_bound (N : ℕ) [NeZero N] (F : ℍ→ℂ) (Θ : ℍ→ℍ→ℂ) (hF : Continuous F)
    (hΘ : Continuous (fun p : ℍ×ℍ=>Θ p.1 p.2)) {k : ℕ} (hg : Growth k Θ)
    (hd : AllCuspDecay F) {K : Set ℍ} (hK : IsCompact K) :
    ∃B : ℝ,0≤B ∧ ∀z∈domain N,∀τ∈K,‖pairing F Θ z τ‖≤B := by
  let : Fintype (EffectiveModular ⧸ group N) := Fintype.ofFinite _
  have hi (i : EffectiveModular ⧸ group N) : ∃B : ℝ,0≤B ∧
      ∀z∈ModularGroup.fd,∀τ∈K,‖pairing F Θ (tileMatrix N i • z) τ‖≤B := by
    obtain ⟨A,hA,b,hb,Y,h⟩ := hd (tileMatrix N i)
    exact tile_bound F Θ hF hΘ hg (tileMatrix N i) hA hb h hK
  choose B hB hbound using hi
  refine ⟨∑i,B i,Finset.sum_nonneg (fun i _=>hB i),?_⟩
  intro z hz τ hτ
  obtain ⟨i,w,hw,rfl⟩ := Set.mem_iUnion.mp hz
  simpa only [tileMatrix_smul] using (hbound i w (ModularGroup.fdo_subset_fd hw) τ hτ).trans
    (Finset.single_le_sum (fun j _=>hB j) (Finset.mem_univ i))

lemma integrable_pairing (N : ℕ) [NeZero N] (F : ℍ→ℂ) (Θ : ℍ→ℍ→ℂ) (hF : Continuous F)
    (hΘ : Continuous (fun p : ℍ×ℍ=>Θ p.1 p.2)) {k : ℕ} (hg : Growth k Θ)
    (hd : AllCuspDecay F) (τ : ℍ) :
    Integrable (fun z=>pairing F Θ z τ) (volume.restrict (domain N)) := by
  obtain ⟨B,hB,hbound⟩ := domain_bound N F Θ hF hΘ hg hd (isCompact_singleton (x:=τ))
  have hc : Continuous (fun z=>pairing F Θ z τ) :=
    (continuous_pairing F Θ hF hΘ).comp (continuous_id.prodMk continuous_const)
  apply (integrableOn_const (volume_lt_top N).ne (C:=B)).mono' hc.aestronglyMeasurable
  exact (ae_restrict_mem (measurableSet_domain N)).mono (fun z hz=>hbound z hz τ (mem_singleton τ))

lemma continuous_integral (N : ℕ) [NeZero N] (F : ℍ→ℂ) (Θ : ℍ→ℍ→ℂ) (hF : Continuous F)
    (hΘ : Continuous (fun p : ℍ×ℍ=>Θ p.1 p.2)) {k : ℕ} (hg : Growth k Θ)
    (hd : AllCuspDecay F) : Continuous (fun τ=>∫z in domain N,pairing F Θ z τ) := by
  rw [continuous_iff_continuousAt]
  intro τ
  obtain ⟨K,hK,hKτ⟩ := exists_compact_mem_nhds τ
  obtain ⟨B,hB,hbound⟩ := domain_bound N F Θ hF hΘ hg hd hK
  apply continuousAt_of_dominated (bound:=fun _ : ℍ=>B)
  · exact Filter.Eventually.of_forall (fun t=>
      ((continuous_pairing F Θ hF hΘ).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
  · filter_upwards [hKτ] with t ht
    exact (ae_restrict_mem (measurableSet_domain N)).mono (fun z hz=>hbound z hz t ht)
  · exact integrableOn_const (volume_lt_top N).ne
  · exact Filter.Eventually.of_forall (fun z=>
      ((continuous_pairing F Θ hF hΘ).comp (continuous_const.prodMk continuous_id)).continuousAt)

end DirichletWeylBound.ThetaPolynomialDomainPairing
