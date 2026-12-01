module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhTransverseRetained
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellVectorNonstationary

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortSinhVectorLocalization
open AdmissibleShortSinhTransverseRetained AdmissibleShortSinhShellSupport GaussianTransverseChart

abbrev Jet (J : ℕ) := ProductMellin.Space 4 [×J]→L[ℝ] ℂ

def jet {q : ℕ}(χ : DirichletCharacter ℂ q)(J j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r R : ℝ)(a : Fin 3→ℝ)(z : ProductMellin.Space 4)(w : ℝ) : Jet J :=
  iteratedFDeriv ℝ J (fun z=>retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,w)) z

lemma smooth {q : ℕ}(χ : DirichletCharacter ℂ q)(J j l m : ℕ)
    (σ : ℝ){s T Δ b : ℝ}(hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)
    (Y₁ Y₂ u r R : ℝ)(a : Fin 3→ℝ)(z : ProductMellin.Space 4) :
    ContDiff ℝ ∞ (jet χ J j l m σ s T Δ b Y₁ Y₂ u r R a z) := by
  have hf := AdmissibleShortSinhTransverseRetained.smooth χ j l m σ hs hΔ hDT hb Y₁ Y₂ u r R a
  have he : jet χ J j l m σ s T Δ b Y₁ Y₂ u r R a z =
      fun w=>PartialJetNorm.restrictFirst J
        (iteratedFDeriv ℝ J (retained χ j l m σ s T Δ b Y₁ Y₂ u r R a) (z,w)) := by
    funext w
    exact PartialJetNorm.slice_eq hf J z w
  rw [he]
  exact (PartialJetNorm.restrictFirst J).contDiff.comp
    ((hf.iteratedFDeriv_right (by simp : ∞+J≤∞)).comp (contDiff_const.prodMk contDiff_id))

lemma support {q : ℕ}(χ : DirichletCharacter ℂ q)(J j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r R : ℝ)(a : Fin 3→ℝ)(z : ProductMellin.Space 4) :
    Function.support (jet χ J j l m σ s T Δ b Y₁ Y₂ u r R a z)⊆Icc (1/2:ℝ) 2 := by
  intro w hw
  by_contra hn
  have he : (fun z=>retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,w))=0 := by
    funext z
    by_contra hz
    exact hn (AdmissibleShortSinhTransverseRetained.support χ j l m σ s T Δ b Y₁ Y₂ u r R a (subset_closure hz)).2
  apply hw
  simp only [jet,he,iteratedFDeriv_zero,Pi.zero_apply]

/-- Genuine transverse operator jets retain arbitrary signed spectral localization. -/
theorem exists_bound : ∃K : ℝ,1≤K ∧ ∀M N J j l m : ℕ,∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R y : ℝ)
      (a : Fin 3→ℝ)(z : ProductMellin.Space 4),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 2≤Real.exp (u+z 3) →
      0<r → r≤1/2 → scaled a z∈parameterBox →
      (K*|y|≤T*r ∨ 4*K*T*r≤|y| ∨ 0≤b*y) →
      ‖∫w : ℝ,Complex.exp ((SinhResidualPhase.phase (-b) y (r*w):ℂ)*I) •
        jet χ J j l m σ s T Δ b Y₁ Y₂ u r R a z w‖≤
        C*(Real.exp (u+z 3)/2)^(-3/2:ℝ)/(1+Δ*r/2)^M/(T*r+|y|)^N := by
  classical
  obtain ⟨K,hK,hosc⟩ := SinhShellVectorNonstationary.exists_bound
  refine ⟨K,hK,?_⟩
  intro M N J j l m
  obtain ⟨D,hD,hd⟩ := hosc N
  choose C hC hb using fun k : Fin (N+1)=>AdmissibleShortSinhTransverseRetained.exists_mixed_bound M J k.val j l m
  let B : ℝ := 1+∑k,C k
  have hB : 0<B := by
    have hh : 0≤∑k,C k := Finset.sum_nonneg (fun k _=>(hC k).le)
    dsimp [B];linarith only [hh]
  have hCB (k : Fin (N+1)) : C k≤B := by
    have hh := Finset.single_le_sum (fun i _=>(hC i).le) (Finset.mem_univ k)
    dsimp [B];linarith only [hh]
  refine ⟨D*B,by positivity,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ u r R y a z hσ hs hΔ hDT hbt hL hr hr1 ha hout
  have hT : 0<T := by nlinarith only [hΔ,hDT]
  let f := jet χ J j l m σ s T Δ b Y₁ Y₂ u r R a z
  have hf := smooth χ J j l m σ hs hΔ (by nlinarith only [hΔ,hDT] : Δ≤T) hbt.le Y₁ Y₂ u r R a z
  have hfs := support χ J j l m σ s T Δ b Y₁ Y₂ u r R a z
  let A := B*(Real.exp (u+z 3)/2)^(-3/2:ℝ)/(1+Δ*r/2)^M
  have hA : 0≤A := by dsimp [A];positivity
  have hj (k : ℕ)(hk : k≤N)(w : ℝ)(hw : w∈Icc (1/2:ℝ) 2) :
      ‖iteratedFDeriv ℝ k f w‖≤A := by
    let i : Fin (N+1) := ⟨k,by omega⟩
    have hh := hb i χ σ s T Δ b Y₁ Y₂ u r R a z hσ hs hΔ hDT hbt hL ⟨hr.le,hr1⟩ ha w
    apply hh.trans
    dsimp [A]
    gcongr
    · exact hCB i
    · have hm := mul_le_mul_of_nonneg_left hw.1 (mul_nonneg (by linarith only [hΔ] : 0≤Δ) hr.le)
      exact (show Δ*r/2≤Δ*r*w by nlinarith only [hm]).trans (le_abs_self _)
  have hh := hd f hf hfs T b y r A hT.le hbt ⟨hr.le,hr1⟩
    (add_pos_of_pos_of_nonneg (mul_pos hT hr) (abs_nonneg y)) hA hout hj
  rw [SinhShellVectorNonstationary.norm_original hfs hr b y]
  exact hh.trans_eq (by dsimp [A];ring)

end DirichletWeylBound.AdmissibleShortSinhVectorLocalization
