module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortGlobalTransverseJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLocalizedJointJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.UniformLogProfileFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortUniformLocalizedJets
open AdmissibleShortTransverseGeometry GaussianTransverseChart AdmissibleShortTransverseJointJets
open AdmissibleShortLocalizedJointJets GaussianTransverseJointChart

/-- Actual compact logarithmic localization preserves the global-v transverse jet bound. -/
theorem exists_global_bound {P : Type*} (F : UniformLogProfileFamily P)
    {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (M N j l m : ℕ) :
    ∃C : ℝ,0<C ∧
    ∀p : P,∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b u r₁ r₂ : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → ∀z : Space,∀v : ℝ,
      (∀z∈tsupport (F.value p),0≤u+z 3 ∧ scaled a z∈A) →
      ‖iteratedFDeriv ℝ N (fun y => localized χ j l m (F.value p) σ s T Δ b u r₁ r₂ a (y,v)) z‖ ≤
        C*(Real.exp u)^(-3/2 : ℝ)/(1+Δ*|v|)^M := by
  classical
  choose C hC hb using fun k : Fin (N+1) =>
    AdmissibleShortGlobalTransverseJets.exists_bound hA M k.val j l m
  let B : ℝ := 1+∑k,C k
  have hB : 0<B := by
    have hsum : 0≤∑k,C k := Finset.sum_nonneg (fun k _ => (hC k).le)
    dsimp [B]
    linarith
  have hCB (k : Fin (N+1)) : C k≤B := by
    have hh : C k≤∑i,C i := Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ k)
    dsimp [B]
    linarith
  obtain ⟨D,hD,hGj⟩ := F.jets N
  have hec : Continuous (fun z : Space => Real.exp ((-3/2:ℝ)*z 3)) :=
    Real.continuous_exp.comp (continuous_const.mul (ProductMellin.contDiff_coordinate 3).continuous)
  obtain ⟨E,hE⟩ := F.compact.exists_bound_of_continuousOn hec.continuousOn
  let E' : ℝ := max E 1
  have hE' : 0<E' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨2^N*D*B*E',by positivity,?_⟩
  intro p q χ
  have hG := F.smooth p
  have hGc := F.compact_value p
  revert χ
  intro χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt z v hpar
  have hf : ContDiff ℝ ∞ (fun y => body χ j l m σ s T Δ b u r₁ r₂ a (y,v)) :=
    (contDiff_body χ j l m σ hs hΔ (by nlinarith : Δ≤T) hbt.le u r₁ r₂ a).comp
      (contDiff_id.prodMk contDiff_const)
  by_cases hz : z∈tsupport (F.value p)
  · have hbody (k : ℕ) (hk : k≤N) :
        ‖iteratedFDeriv ℝ k (fun y => body χ j l m σ s T Δ b u r₁ r₂ a (y,v)) z‖≤
          B*(Real.exp (u+z 3))^(-3/2 : ℝ)/(1+Δ*|v|)^M := by
      let i : Fin (N+1) := ⟨k,by omega⟩
      have hh := hb i χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt z v (hpar z hz).1 (hpar z hz).2
      apply hh.trans
      gcongr
      exact hCB i
    have hsum : (∑i∈Finset.range (N+1),(N.choose i:ℝ))=2^N := by exact_mod_cast Nat.sum_range_choose N
    have hJ := norm_iteratedFDeriv_mul_le hG hf z (n := N) (by simp)
    change ‖iteratedFDeriv ℝ N (fun y => localized χ j l m (F.value p) σ s T Δ b u r₁ r₂ a (y,v)) z‖≤_ at hJ
    have he : Real.exp ((-3/2:ℝ)*z 3)≤E' := by
      have hh := hE z (F.support p hz)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hh
      exact hh.trans (le_max_left _ _)
    apply hJ.trans
    calc
      _ ≤ ∑i∈Finset.range (N+1),(N.choose i:ℝ)*D*
        (B*(Real.exp (u+z 3))^(-3/2 : ℝ)/(1+Δ*|v|)^M) := by
          apply Finset.sum_le_sum
          intro i hi
          gcongr
          · exact hGj p i (by have := Finset.mem_range.mp hi;omega) z (F.support p hz)
          · exact hbody (N-i) (by omega)
      _ = 2^N*D*B*(Real.exp (u+z 3))^(-3/2 : ℝ)/(1+Δ*|v|)^M := by
        simp_rw [mul_assoc]
        rw [←Finset.sum_mul,hsum]
        ring
      _ = (2^N*D*B*Real.exp ((-3/2:ℝ)*z 3))*(Real.exp u)^(-3/2 : ℝ)/(1+Δ*|v|)^M := by
        rw [exp_rpow_add]
        ring
      _ ≤ _ := by gcongr
  · have hsupp : tsupport (fun y => localized χ j l m (F.value p) σ s T Δ b u r₁ r₂ a (y,v))⊆tsupport (F.value p) :=
      tsupport_mul_subset_left
    have hzero : iteratedFDeriv ℝ N (fun y => localized χ j l m (F.value p) σ s T Δ b u r₁ r₂ a (y,v)) z=0 := by
      by_contra hn
      exact hz (hsupp (support_iteratedFDeriv_subset N hn))
    rw [hzero,norm_zero]
    positivity

/-- Every localized actual joint (z,v) jet has the genuine Gaussian saving and spectral decay.
The compact spatial weight is fixed; no quantitative density-jet premise is assumed. -/
theorem exists_joint_bound {P : Type*} (F : UniformLogProfileFamily P)
    (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (M N j l m : ℕ) :
    ∃C : ℝ,0<C ∧
    ∀α : P,∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b u r₁ r₂ : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → ∀p : Joint,p.2∈Icc v₀ v₁ →
      (∀z∈tsupport (F.value α),0≤u+z 3 ∧ scaled a z∈A) →
      ‖iteratedFDeriv ℝ N (localized χ j l m (F.value α) σ s T Δ b u r₁ r₂ a) p‖ ≤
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
  obtain ⟨D,hD,hGj⟩ := F.jets N
  have hec : Continuous (fun z : Space => Real.exp ((-3/2:ℝ)*z 3)) :=
    Real.continuous_exp.comp (continuous_const.mul (ProductMellin.contDiff_coordinate 3).continuous)
  obtain ⟨E,hE⟩ := F.compact.exists_bound_of_continuousOn hec.continuousOn
  let E' : ℝ := max E 1
  have hE' : 0<E' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨2^N*D*B*E',by positivity,?_⟩
  intro α q χ
  have hG := F.smooth α
  have hGc := F.compact_value α
  have hGjoint : ContDiff ℝ ∞ (fun p : Joint => F.value α p.1) := hG.comp contDiff_fst
  revert χ
  intro χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt p hv hpar
  have hf := contDiff_body χ j l m σ hs hΔ (by nlinarith : Δ≤T) hbt.le u r₁ r₂ a
  by_cases hz : p.1∈tsupport (F.value α)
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
    change ‖iteratedFDeriv ℝ N (localized χ j l m (F.value α) σ s T Δ b u r₁ r₂ a) p‖≤_ at hJ
    have he : Real.exp ((-3/2:ℝ)*p.1 3)≤E' := by
      have hh := hE p.1 (F.support α hz)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hh
      exact hh.trans (le_max_left _ _)
    apply hJ.trans
    calc
      _ ≤ ∑i∈Finset.range (N+1),(N.choose i:ℝ)*D*
        (B*Δ^N*(Real.exp (u+p.1 3))^(-3/2 : ℝ)/(1+Δ*|p.2|)^M) := by
          apply Finset.sum_le_sum
          intro i hi
          gcongr
          · exact (UniformLogProfileFamily.norm_fst_le hG i p).trans
              (hGj α i (by have := Finset.mem_range.mp hi;omega) p.1 (F.support α hz))
          · exact hbody (N-i) (by omega)
      _ = 2^N*D*B*Δ^N*(Real.exp (u+p.1 3))^(-3/2 : ℝ)/(1+Δ*|p.2|)^M := by
        simp_rw [mul_assoc]
        rw [←Finset.sum_mul,hsum]
        ring
      _ = (2^N*D*B*Real.exp ((-3/2:ℝ)*p.1 3))*Δ^N*(Real.exp u)^(-3/2 : ℝ)/(1+Δ*|p.2|)^M := by
        rw [exp_rpow_add]
        ring
      _ ≤ _ := by gcongr
  · have hsupp : tsupport (localized χ j l m (F.value α) σ s T Δ b u r₁ r₂ a) ⊆
        Prod.fst ⁻¹' tsupport (F.value α) :=
      tsupport_mul_subset_left.trans (tsupport_comp_subset_preimage (F.value α) continuous_fst)
    have hzero : iteratedFDeriv ℝ N (localized χ j l m (F.value α) σ s T Δ b u r₁ r₂ a) p=0 := by
      by_contra hn
      exact hz (hsupp (support_iteratedFDeriv_subset N hn))
    rw [hzero,norm_zero]
    positivity

/-- Mixed transverse/v jets of the genuinely localized Gaussian, with all compact-weight
seminorms constructed and the original base exp(u)^(-3/2) normalization retained. -/
theorem exists_mixed_bound {P : Type*} (F : UniformLogProfileFamily P)
    (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (M N L j l m : ℕ) :
    ∃C : ℝ,0<C ∧
    ∀α : P,∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b u r₁ r₂ : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → ∀z : Space,∀v : ℝ,v∈Icc v₀ v₁ →
      (∀y∈tsupport (F.value α),0≤u+y 3 ∧ scaled a y∈A) →
      ‖iteratedFDeriv ℝ L (fun w => iteratedFDeriv ℝ N
        (fun y => localized χ j l m (F.value α) σ s T Δ b u r₁ r₂ a (y,w)) z) v‖ ≤
        C*Δ^(N+L)*(Real.exp u)^(-3/2 : ℝ)/(1+Δ*|v|)^M := by
  obtain ⟨C,hC,hb⟩ := exists_joint_bound F v₀ v₁ hA M (N+L) j l m
  refine ⟨C,hC,?_⟩
  intro α q χ
  have hG := F.smooth α
  have hGc := F.compact_value α
  have hGjoint : ContDiff ℝ ∞ (fun p : Joint => F.value α p.1) := hG.comp contDiff_fst
  revert χ
  intro χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt z v hv hpar
  have hf : ContDiff ℝ ∞ (localized χ j l m (F.value α) σ s T Δ b u r₁ r₂ a) :=
    (hG.comp contDiff_fst).mul
      (contDiff_body χ j l m σ hs hΔ (by nlinarith : Δ≤T) hbt.le u r₁ r₂ a)
  exact (PartialJetNorm.norm_mixed_le hf N L z v).trans
    (hb α χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt (z,v) hv hpar)

end DirichletWeylBound.AdmissibleShortUniformLocalizedJets
