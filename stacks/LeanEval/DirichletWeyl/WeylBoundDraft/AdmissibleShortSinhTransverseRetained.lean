module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhTransverseJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellTransverseCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhRetainedJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortSinhTransverseRetained
open AdmissibleShortSinhTransverseJets AdmissibleShortSinhShellSupport GaussianTransverseChart

def retained {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r R : ℝ)(a : Fin 3→ℝ)(p : SinhShellTransverseChart.Domain) : ℂ :=
  SinhShellTransverseCutoff.cutoff (u-Real.log R) p*physical χ j l m σ s T Δ b Y₁ Y₂ u r a p

lemma smooth {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ : ℝ){s T Δ b : ℝ}(hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)
    (Y₁ Y₂ u r R : ℝ)(a : Fin 3→ℝ) :
    ContDiff ℝ ∞ (retained χ j l m σ s T Δ b Y₁ Y₂ u r R a) :=
  (SinhShellTransverseCutoff.smooth _).mul (AdmissibleShortSinhTransverseJets.smooth χ j l m σ hs hΔ hDT hb Y₁ Y₂ u r a)

lemma support {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r R : ℝ)(a : Fin 3→ℝ) :
    tsupport (retained χ j l m σ s T Δ b Y₁ Y₂ u r R a)⊆univ ×ˢ Icc (1/2:ℝ) 2 :=
  tsupport_mul_subset_left.trans
    (closure_minimal (SinhShellTransverseCutoff.support _) (isClosed_univ.prod isClosed_Icc))

/-- The literal original retained shell at the moving four H coordinates, including nearzero ratio. -/
lemma original {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r : ℝ){R : ℝ}(hR : 0<R)(a : Fin 3→ℝ)(z : ProductMellin.Space 4)(w : ℝ) :
    retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,w)=
      AdmissibleShortSinhRetainedJets.retained χ j l m σ s T Δ b Y₁ Y₂
        (Real.exp (u+z 3)) r (R/Real.exp (u+z 3)) (scaled a z) w := by
  rw [retained,SinhShellTransverseCutoff.original u hR,physical_shell]
  rfl

/-- Actual joint log-H and shell jets retain the Gaussian saving with no original-cutoff derivative cost. -/
theorem exists_bound (M N j l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R : ℝ)(a : Fin 3→ℝ)
      (z : ProductMellin.Space 4),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 2≤Real.exp (u+z 3) →
      r∈Icc (0:ℝ) (1/2) → scaled a z∈parameterBox → ∀w : ℝ,
      ‖iteratedFDeriv ℝ N (retained χ j l m σ s T Δ b Y₁ Y₂ u r R a) (z,w)‖≤
        C*(Real.exp (u+z 3)/2)^(-3/2:ℝ)/(1+|Δ*r*w|)^M := by
  classical
  choose C hC hb using fun k : Fin (N+1)=>AdmissibleShortSinhTransverseJets.exists_bound M k.val j l m
  let B : ℝ := 1+∑k,C k
  have hB : 0<B := by
    have hh : 0≤∑k,C k := Finset.sum_nonneg (fun k _=>(hC k).le)
    dsimp [B];linarith only [hh]
  have hCB (k : Fin (N+1)) : C k≤B := by
    have hh := Finset.single_le_sum (fun i _=>(hC i).le) (Finset.mem_univ k)
    dsimp [B];linarith only [hh]
  obtain ⟨D,hD,hd⟩ := SinhShellTransverseCutoff.exists_bound N
  refine ⟨2^N*D*B,by positivity,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ u r R a z hσ hs hΔ hDT hbt hL hr ha w
  by_cases hw : w∈Icc (1/2:ℝ) 2
  · have hf := AdmissibleShortSinhTransverseJets.smooth χ j l m σ hs hΔ
      (by nlinarith only [hΔ,hDT] : Δ≤T) hbt.le Y₁ Y₂ u r a
    have hbody (k : ℕ)(hk : k≤N) :
        ‖iteratedFDeriv ℝ k (physical χ j l m σ s T Δ b Y₁ Y₂ u r a) (z,w)‖≤
          B*(Real.exp (u+z 3)/2)^(-3/2:ℝ)/(1+|Δ*r*w|)^M := by
      let i : Fin (N+1) := ⟨k,by omega⟩
      exact (hb i χ σ s T Δ b Y₁ Y₂ u r a z hσ hs hΔ hDT hbt hL hr ha w hw).trans (by gcongr;exact hCB i)
    have hsum : (∑i∈Finset.range (N+1),(N.choose i:ℝ))=2^N := by exact_mod_cast Nat.sum_range_choose N
    have hj := norm_iteratedFDeriv_mul_le (SinhShellTransverseCutoff.smooth (u-Real.log R)) hf (z,w) (n:=N) (by simp)
    change ‖iteratedFDeriv ℝ N (retained χ j l m σ s T Δ b Y₁ Y₂ u r R a) (z,w)‖≤_ at hj
    apply hj.trans
    calc
      _ ≤ ∑i∈Finset.range (N+1),(N.choose i:ℝ)*D*(B*(Real.exp (u+z 3)/2)^(-3/2:ℝ)/(1+|Δ*r*w|)^M) := by
        apply Finset.sum_le_sum
        intro i hi
        gcongr
        · exact hd _ i (by have := Finset.mem_range.mp hi;omega) (z,w)
        · exact hbody (N-i) (by omega)
      _ = _ := by simp_rw [mul_assoc];rw [←Finset.sum_mul,hsum];ring
  · have hz : iteratedFDeriv ℝ N (retained χ j l m σ s T Δ b Y₁ Y₂ u r R a) (z,w)=0 := by
      by_contra hn
      exact hw (support χ j l m σ s T Δ b Y₁ Y₂ u r R a (support_iteratedFDeriv_subset N hn)).2
    rw [hz,norm_zero]
    positivity

/-- Actual operator-valued transverse jets and their true shell derivatives. -/
theorem exists_mixed_bound (M J K j l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R : ℝ)(a : Fin 3→ℝ)
      (z : ProductMellin.Space 4),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 2≤Real.exp (u+z 3) →
      r∈Icc (0:ℝ) (1/2) → scaled a z∈parameterBox → ∀w : ℝ,
      ‖iteratedFDeriv ℝ K (fun w=>iteratedFDeriv ℝ J
        (fun z=>retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,w)) z) w‖≤
        C*(Real.exp (u+z 3)/2)^(-3/2:ℝ)/(1+|Δ*r*w|)^M := by
  obtain ⟨C,hC,hb⟩ := exists_bound M (J+K) j l m
  refine ⟨C,hC,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ u r R a z hσ hs hΔ hDT hbt hL hr ha w
  have hf := smooth χ j l m σ hs hΔ (by nlinarith only [hΔ,hDT] : Δ≤T) hbt.le Y₁ Y₂ u r R a
  exact (PartialJetNorm.norm_mixed_le hf J K z w).trans
    (hb χ σ s T Δ b Y₁ Y₂ u r R a z hσ hs hΔ hDT hbt hL hr ha w)

end DirichletWeylBound.AdmissibleShortSinhTransverseRetained
