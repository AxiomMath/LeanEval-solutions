module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransversePhysicalJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortLocalizedTransverseJets
open AdmissibleShortTransverseGeometry GaussianTransverseChart AdmissibleShortTransversePhysicalJets

lemma exp_rpow_add (u z p : ℝ) : (Real.exp (u+z))^p=(Real.exp u)^p*Real.exp (p*z) := by
  simp only [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  rw [←Real.exp_add]
  congr 1
  ring

def localized {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (G : Space → ℂ)
    (σ s T Δ b u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (v : ℝ) (z : Space) : ℂ :=
  G z*body χ j l m σ s T Δ b u r₁ r₂ a v z

/-- Every localized actual transverse jet has the genuine Gaussian saving and spectral decay.
The compact spatial weight is fixed; no quantitative density-jet premise is assumed. -/
theorem exists_bound {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (M N j l m : ℕ) :
    ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b u r₁ r₂ v : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → v∈Icc v₀ v₁ →
      (∀z∈tsupport G,0≤u+z 3 ∧ scaled a z∈A) → ∀z : Space,
      ‖iteratedFDeriv ℝ N (localized χ j l m G σ s T Δ b u r₁ r₂ a v) z‖ ≤
        C*Δ^N*(Real.exp u)^(-3/2 : ℝ)/(1+Δ*|v|)^M := by
  classical
  choose C hC hb using fun k : Fin (N+1) =>
    AdmissibleShortTransversePhysicalJets.exists_bound v₀ v₁ hA M k.val j l m
  let B : ℝ := 1+∑k,C k
  have hB : 0<B := by
    have hsum : 0≤∑k,C k := Finset.sum_nonneg (fun k _ => (hC k).le)
    dsimp [B]
    linarith
  have hCB (k : Fin (N+1)) : C k≤B := by
    have hh : C k≤∑i,C i := Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ k)
    dsimp [B]
    linarith
  obtain ⟨D,hD,hGj⟩ := CompactJetBounds.exists_jet_bound hG hGc N
  have hec : Continuous (fun z : Space => Real.exp ((-3/2:ℝ)*z 3)) :=
    Real.continuous_exp.comp (continuous_const.mul (ProductMellin.contDiff_coordinate 3).continuous)
  obtain ⟨E,hE⟩ := hGc.exists_bound_of_continuousOn hec.continuousOn
  let E' : ℝ := max E 1
  have hE' : 0<E' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨2^N*D*B*E',by positivity,?_⟩
  intro q χ σ s T Δ b u r₁ r₂ v a hσ hs hΔ hDT hbt hv hpar z
  have hf := contDiff_body χ j l m σ hs hΔ (by nlinarith : Δ≤T) hbt.le u r₁ r₂ a v
  by_cases hz : z∈tsupport G
  · have hbody (k : ℕ) (hk : k≤N) :
        ‖iteratedFDeriv ℝ k (body χ j l m σ s T Δ b u r₁ r₂ a v) z‖≤
          B*Δ^N*(Real.exp (u+z 3))^(-3/2 : ℝ)/(1+Δ*|v|)^M := by
      let i : Fin (N+1) := ⟨k,by omega⟩
      have hh := hb i χ σ s T Δ b u r₁ r₂ v a hσ hs hΔ hDT hbt hv z (hpar z hz).1 (hpar z hz).2
      apply hh.trans
      gcongr
      exact hCB i
    have hsum : (∑i∈Finset.range (N+1),(N.choose i:ℝ))=2^N := by exact_mod_cast Nat.sum_range_choose N
    have hJ := norm_iteratedFDeriv_mul_le hG hf z (n := N) (by simp)
    change ‖iteratedFDeriv ℝ N (localized χ j l m G σ s T Δ b u r₁ r₂ a v) z‖≤_ at hJ
    have he : Real.exp ((-3/2:ℝ)*z 3)≤E' := by
      have hh := hE z hz
      rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hh
      exact hh.trans (le_max_left _ _)
    apply hJ.trans
    calc
      _ ≤ ∑i∈Finset.range (N+1),(N.choose i:ℝ)*D*
        (B*Δ^N*(Real.exp (u+z 3))^(-3/2 : ℝ)/(1+Δ*|v|)^M) := by
          apply Finset.sum_le_sum
          intro i hi
          gcongr
          · exact hGj i (by have := Finset.mem_range.mp hi;omega) z hz
          · exact hbody (N-i) (by omega)
      _ = 2^N*D*B*Δ^N*(Real.exp (u+z 3))^(-3/2 : ℝ)/(1+Δ*|v|)^M := by
        simp_rw [mul_assoc]
        rw [←Finset.sum_mul,hsum]
        ring
      _ = (2^N*D*B*Real.exp ((-3/2:ℝ)*z 3))*Δ^N*(Real.exp u)^(-3/2 : ℝ)/(1+Δ*|v|)^M := by
        rw [exp_rpow_add]
        ring
      _ ≤ _ := by gcongr
  · have hc : HasCompactSupport (localized χ j l m G σ s T Δ b u r₁ r₂ a v) := hGc.mul_right
    have hsupp : tsupport (localized χ j l m G σ s T Δ b u r₁ r₂ a v) ⊆ tsupport G := tsupport_mul_subset_left
    have hzero : iteratedFDeriv ℝ N (localized χ j l m G σ s T Δ b u r₁ r₂ a v) z=0 := by
      by_contra hn
      exact hz (hsupp (support_iteratedFDeriv_subset N hn))
    rw [hzero,norm_zero]
    positivity

end DirichletWeylBound.AdmissibleShortLocalizedTransverseJets
