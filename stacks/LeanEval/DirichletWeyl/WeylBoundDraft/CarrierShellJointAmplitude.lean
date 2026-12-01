module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierJointRescale
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortUniformLocalizedJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierShellJointAmplitude
open Complex Real Set
open scoped ContDiff
open AdmissibleShortTransverseGeometry GaussianTransverseChart GaussianTransverseJointChart
open AdmissibleShortLocalizedJointJets

/-- The genuine fixed physical cutoff and dyadic shell cutoff. -/
def cutoff (ψ κ : ℝ→ℂ)(r : ℝ)(p : Joint) : ℂ := ψ (r*p.2)*κ p.2

lemma smooth_cutoff_family {ψ κ : ℝ→ℂ}(hψ : ContDiff ℝ ∞ ψ)(hκ : ContDiff ℝ ∞ κ) :
    ContDiff ℝ ∞ (fun p : Joint×ℝ=>cutoff ψ κ p.2 p.1) :=
  (hψ.comp (contDiff_snd.mul contDiff_fst.snd)).mul (hκ.comp contDiff_fst.snd)

lemma smooth_cutoff {ψ κ : ℝ→ℂ}(hψ : ContDiff ℝ ∞ ψ)(hκ : ContDiff ℝ ∞ κ)(r : ℝ) :
    ContDiff ℝ ∞ (cutoff ψ κ r) :=
  (smooth_cutoff_family hψ hκ).comp (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ (fun _ : Joint=>r)))

/-- Original localized Gaussian amplitude on the rescaled shell; no phase has been differentiated. -/
def amplitude {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(G : Space→ℂ)(ψ κ : ℝ→ℂ)
    (r σ s T Δ b u r₁ r₂ : ℝ)(a : Fin 3→ℝ)(p : Joint) : ℂ :=
  cutoff ψ κ r p*localized χ j l m G σ s T Δ b u r₁ r₂ a (p.1,r*p.2)

lemma smooth {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ){G : Space→ℂ}{ψ κ : ℝ→ℂ}
    (hG : ContDiff ℝ ∞ G)(hψ : ContDiff ℝ ∞ ψ)(hκ : ContDiff ℝ ∞ κ)
    (r σ : ℝ){s T Δ b : ℝ}(hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hbt : |b|≤T)
    (u r₁ r₂ : ℝ)(a : Fin 3→ℝ) :
    ContDiff ℝ ∞ (amplitude χ j l m G ψ κ r σ s T Δ b u r₁ r₂ a) := by
  have hg : ContDiff ℝ ∞ (localized χ j l m G σ s T Δ b u r₁ r₂ a) :=
    (hG.comp contDiff_fst).mul (AdmissibleShortTransverseJointJets.contDiff_body χ j l m σ hs hΔ hDT hbt u r₁ r₂ a)
  exact (smooth_cutoff hψ hκ r).mul (hg.comp (by fun_prop : ContDiff ℝ ∞ (fun p : Joint=>(p.1,r*p.2))))

/-- The true amplitude retains its compact logarithmic support and the literal shell support. -/
lemma support {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ){G : Space→ℂ}(ψ : ℝ→ℂ){κ : ℝ→ℂ}
    {K : Set Space}(hK : IsClosed K)(hG : tsupport G⊆K)(hκ : Function.support κ⊆Icc (-2:ℝ) 2)
    (r σ s T Δ b u r₁ r₂ : ℝ)(a : Fin 3→ℝ) :
    tsupport (amplitude χ j l m G ψ κ r σ s T Δ b u r₁ r₂ a)⊆K×ˢIcc (-2:ℝ) 2 := by
  apply closure_minimal _ (hK.prod isClosed_Icc)
  intro p hp
  obtain ⟨hc,hb⟩ := mul_ne_zero_iff.mp hp
  exact ⟨hG (subset_closure (mul_ne_zero_iff.mp hb).1),hκ (mul_ne_zero_iff.mp hc).2⟩

/-- Genuine full joint shell-amplitude jets with honest fixed Delta loss and the original exp(u)^(-3/2). -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P){A : Set (Fin 3→ℝ)}(hA : IsCompact A)
    {ψ κ : ℝ→ℂ}(hψ : ContDiff ℝ ∞ ψ)(hκ : ContDiff ℝ ∞ κ)(N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀α : P,∀ {q : ℕ}(χ : DirichletCharacter ℂ q),
    ∀r σ s T Δ b u r₁ r₂ : ℝ,∀a : Fin 3→ℝ,
    |r|≤1 → σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
    (∀z∈tsupport (F.value α),0≤u+z 3 ∧ scaled a z∈A) → ∀n≤N,∀p : Joint,p.1∈F.supportSet → |p.2|≤2 →
    ‖iteratedFDeriv ℝ n (amplitude χ j l m (F.value α) ψ κ r σ s T Δ b u r₁ r₂ a) p‖≤
      C*Δ^N*(Real.exp u)^(-3/2:ℝ) := by
  classical
  choose C hC hb using fun k : Fin (N+1)=>AdmissibleShortUniformLocalizedJets.exists_joint_bound F (-2) 2 hA 0 k.val j l m
  let B := 1+∑k,C k
  have hB : 0<B := by
    have hh : 0≤∑k,C k := Finset.sum_nonneg (fun k _=>(hC k).le)
    dsimp [B];linarith
  have hCB (k : Fin (N+1)) : C k≤B := by
    have := Finset.single_le_sum (fun k _=>(hC k).le) (Finset.mem_univ k)
    dsimp [B];linarith
  obtain ⟨D,hD,hd⟩ := CompactJetBounds.exists_jet_bound (smooth_cutoff_family hψ hκ)
    ((F.compact.prod (isCompact_Icc : IsCompact (Icc (-2:ℝ) 2))).prod (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1))) N
  refine ⟨2^N*D*B,by positivity,?_⟩
  intro α q χ r σ s T Δ b u r₁ r₂ a hr hσ hs hΔ hDT hbt hpar n hn p hp hu
  have hg : ContDiff ℝ ∞ (localized χ j l m (F.value α) σ s T Δ b u r₁ r₂ a) :=
    ((F.smooth α).comp contDiff_fst).mul (AdmissibleShortTransverseJointJets.contDiff_body χ j l m σ hs hΔ (by nlinarith) hbt.le u r₁ r₂ a)
  have hphysical (k : ℕ)(hk : k≤N) :
      ‖iteratedFDeriv ℝ k (fun p : Joint=>localized χ j l m (F.value α) σ s T Δ b u r₁ r₂ a (p.1,r*p.2)) p‖≤
        B*Δ^N*(Real.exp u)^(-3/2:ℝ) := by
    let i : Fin (N+1) := ⟨k,by omega⟩
    have hv : r*p.2∈Icc (-2:ℝ) 2 := by
      apply abs_le.mp
      rw [abs_mul]
      exact (mul_le_mul hr hu (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hh := hb i α χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt (p.1,r*p.2) hv hpar
    simp only [pow_zero,div_one] at hh
    apply ((CarrierJointRescale.norm_comp hg hr k p).trans hh).trans
    gcongr
    exact hCB i
  have hcut (k : ℕ)(hk : k≤N) : ‖iteratedFDeriv ℝ k (cutoff ψ κ r) p‖≤D :=
    (PartialJetNorm.norm_slice_le (smooth_cutoff_family hψ hκ) k p r).trans
      (hd k hk (p,r) ⟨⟨hp,abs_le.mp hu⟩,abs_le.mp hr⟩)
  have hsum : (∑i∈Finset.range (n+1),(n.choose i:ℝ))=2^n := by exact_mod_cast Nat.sum_range_choose n
  apply (norm_iteratedFDeriv_mul_le (smooth_cutoff hψ hκ r) (hg.comp (by fun_prop : ContDiff ℝ ∞ (fun p : Joint=>(p.1,r*p.2)))) p (n:=n) (by simp)).trans
  calc
    _ ≤ ∑i∈Finset.range (n+1),(n.choose i:ℝ)*D*(B*Δ^N*(Real.exp u)^(-3/2:ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i≤n := by have := Finset.mem_range.mp hi;omega
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hcut i (by omega)) (by positivity))
        (hphysical (n-i) (by omega)) (norm_nonneg _) (by positivity)
    _ = 2^n*D*B*Δ^N*(Real.exp u)^(-3/2:ℝ) := by simp_rw [mul_assoc];rw [←Finset.sum_mul,hsum]
    _ ≤ _ := by gcongr; norm_num

end DirichletWeylBound.CarrierShellJointAmplitude
