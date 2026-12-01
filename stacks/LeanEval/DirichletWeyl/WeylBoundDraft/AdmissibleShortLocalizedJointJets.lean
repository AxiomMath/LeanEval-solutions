module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseJointJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortLocalizedJointJets
open AdmissibleShortTransverseGeometry GaussianTransverseChart GaussianTransverseJointChart AdmissibleShortTransverseJointJets

lemma exp_rpow_add (u z p : ℝ) : (Real.exp (u+z))^p=(Real.exp u)^p*Real.exp (p*z) := by
  simp only [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  rw [←Real.exp_add]
  congr 1
  ring

def localized {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (G : Space → ℂ)
    (σ s T Δ b u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (p : Joint) : ℂ :=
  G p.1*body χ j l m σ s T Δ b u r₁ r₂ a p

/-- Every localized actual joint (z,v) jet has the genuine Gaussian saving and spectral decay.
The compact spatial weight is fixed; no quantitative density-jet premise is assumed. -/
theorem exists_bound {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (M N j l m : ℕ) :
    ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b u r₁ r₂ : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → ∀p : Joint,p.2∈Icc v₀ v₁ →
      (∀z∈tsupport G,0≤u+z 3 ∧ scaled a z∈A) →
      ‖iteratedFDeriv ℝ N (localized χ j l m G σ s T Δ b u r₁ r₂ a) p‖ ≤
        C*Δ^N*(Real.exp u)^(-3/2 : ℝ)/(1+Δ*|p.2|)^M := by
  classical
  choose C hC hb using fun k : Fin (N+1) =>
    AdmissibleShortTransverseJointJets.exists_bound v₀ v₁ hA M k.val j l m
  let B : ℝ := 1+∑k,C k
  have hB : 0<B := by
    have hsum : 0≤∑k,C k := Finset.sum_nonneg (fun k _ => (hC k).le)
    dsimp [B]
    linarith
  have hCB (k : Fin (N+1)) : C k≤B := by
    have hh : C k≤∑i,C i := Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ k)
    dsimp [B]
    linarith
  have hGjoint : ContDiff ℝ ∞ (fun p : Joint => G p.1) := hG.comp contDiff_fst
  obtain ⟨D,hD,hGj⟩ := CompactJetBounds.exists_jet_bound hGjoint (hGc.prod (isCompact_Icc : IsCompact (Icc v₀ v₁))) N
  have hec : Continuous (fun z : Space => Real.exp ((-3/2:ℝ)*z 3)) :=
    Real.continuous_exp.comp (continuous_const.mul (ProductMellin.contDiff_coordinate 3).continuous)
  obtain ⟨E,hE⟩ := hGc.exists_bound_of_continuousOn hec.continuousOn
  let E' : ℝ := max E 1
  have hE' : 0<E' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨2^N*D*B*E',by positivity,?_⟩
  intro q χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt p hv hpar
  have hf := contDiff_body χ j l m σ hs hΔ (by nlinarith : Δ≤T) hbt.le u r₁ r₂ a
  by_cases hz : p.1∈tsupport G
  · have hbody (k : ℕ) (hk : k≤N) :
        ‖iteratedFDeriv ℝ k (body χ j l m σ s T Δ b u r₁ r₂ a) p‖≤
          B*Δ^N*(Real.exp (u+p.1 3))^(-3/2 : ℝ)/(1+Δ*|p.2|)^M := by
      let i : Fin (N+1) := ⟨k,by omega⟩
      have hh := hb i χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt p hv (hpar p.1 hz).1 (hpar p.1 hz).2
      apply hh.trans
      gcongr
      exact hCB i
    have hsum : (∑i∈Finset.range (N+1),(N.choose i:ℝ))=2^N := by exact_mod_cast Nat.sum_range_choose N
    have hJ := norm_iteratedFDeriv_mul_le hGjoint hf p (n := N) (by simp)
    change ‖iteratedFDeriv ℝ N (localized χ j l m G σ s T Δ b u r₁ r₂ a) p‖≤_ at hJ
    have he : Real.exp ((-3/2:ℝ)*p.1 3)≤E' := by
      have hh := hE p.1 hz
      rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hh
      exact hh.trans (le_max_left _ _)
    apply hJ.trans
    calc
      _ ≤ ∑i∈Finset.range (N+1),(N.choose i:ℝ)*D*
        (B*Δ^N*(Real.exp (u+p.1 3))^(-3/2 : ℝ)/(1+Δ*|p.2|)^M) := by
          apply Finset.sum_le_sum
          intro i hi
          gcongr
          · exact hGj i (by have := Finset.mem_range.mp hi;omega) p ⟨hz,hv⟩
          · exact hbody (N-i) (by omega)
      _ = 2^N*D*B*Δ^N*(Real.exp (u+p.1 3))^(-3/2 : ℝ)/(1+Δ*|p.2|)^M := by
        simp_rw [mul_assoc]
        rw [←Finset.sum_mul,hsum]
        ring
      _ = (2^N*D*B*Real.exp ((-3/2:ℝ)*p.1 3))*Δ^N*(Real.exp u)^(-3/2 : ℝ)/(1+Δ*|p.2|)^M := by
        rw [exp_rpow_add]
        ring
      _ ≤ _ := by gcongr
  · have hsupp : tsupport (localized χ j l m G σ s T Δ b u r₁ r₂ a) ⊆
        Prod.fst ⁻¹' tsupport G :=
      tsupport_mul_subset_left.trans (tsupport_comp_subset_preimage G continuous_fst)
    have hzero : iteratedFDeriv ℝ N (localized χ j l m G σ s T Δ b u r₁ r₂ a) p=0 := by
      by_contra hn
      exact hz (hsupp (support_iteratedFDeriv_subset N hn))
    rw [hzero,norm_zero]
    positivity

/-- Mixed transverse/v jets of the genuinely localized Gaussian, with all compact-weight
seminorms constructed and the original base exp(u)^(-3/2) normalization retained. -/
theorem exists_mixed_bound {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (M N L j l m : ℕ) :
    ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b u r₁ r₂ : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → ∀z : Space,∀v : ℝ,v∈Icc v₀ v₁ →
      (∀y∈tsupport G,0≤u+y 3 ∧ scaled a y∈A) →
      ‖iteratedFDeriv ℝ L (fun w => iteratedFDeriv ℝ N
        (fun y => localized χ j l m G σ s T Δ b u r₁ r₂ a (y,w)) z) v‖ ≤
        C*Δ^(N+L)*(Real.exp u)^(-3/2 : ℝ)/(1+Δ*|v|)^M := by
  obtain ⟨C,hC,hb⟩ := exists_bound hG hGc v₀ v₁ hA M (N+L) j l m
  refine ⟨C,hC,?_⟩
  intro q χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt z v hv hpar
  have hf : ContDiff ℝ ∞ (localized χ j l m G σ s T Δ b u r₁ r₂ a) :=
    (hG.comp contDiff_fst).mul
      (contDiff_body χ j l m σ hs hΔ (by nlinarith : Δ≤T) hbt.le u r₁ r₂ a)
  exact (PartialJetNorm.norm_mixed_le hf N L z v).trans
    (hb χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt (z,v) hv hpar)

end DirichletWeylBound.AdmissibleShortLocalizedJointJets
