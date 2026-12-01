module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhAllJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellCutoffJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortSinhRetainedJets
open AdmissibleShortSinhShellPhysical AdmissibleShortSinhShellSupport

def retained {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ L r S : ℝ)(a : Fin 3→ℝ)(w : ℝ) : ℂ :=
  SinhShellCutoff.cutoff S w*physical χ j l m σ s T Δ b Y₁ Y₂ L r a w

lemma smooth {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ : ℝ){s T Δ b L : ℝ}(hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)(hL : 0<L)
    (Y₁ Y₂ r S : ℝ)(a : Fin 3→ℝ) :
    ContDiff ℝ ∞ (retained χ j l m σ s T Δ b Y₁ Y₂ L r S a) :=
  (SinhShellCutoff.smooth S).mul (contDiff_physical χ j l m σ hs hΔ hDT hb hL Y₁ Y₂ r a)

lemma support {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ L r S : ℝ)(a : Fin 3→ℝ) :
    tsupport (retained χ j l m σ s T Δ b Y₁ Y₂ L r S a)⊆Icc (1/2:ℝ) 2 :=
  tsupport_mul_subset_left.trans (SinhShellCutoff.support S)

/-- Original retained cutoff and all genuine moving Gaussian shell derivatives, with no scale-ratio cost. -/
theorem exists_bound (M N j l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ L r S : ℝ)(a : Fin 3→ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 2≤L → r∈Icc (0:ℝ) (1/2) → 0<S → a∈parameterBox →
      ∀w : ℝ,
      ‖iteratedFDeriv ℝ N (retained χ j l m σ s T Δ b Y₁ Y₂ L r S a) w‖≤
        C*(L/2)^(-3/2:ℝ)/(1+|Δ*r*w|)^M := by
  classical
  choose C hC hb using fun k : Fin (N+1)=>AdmissibleShortSinhAllJets.exists_bound M k.val j l m
  let B : ℝ := 1+∑k,C k
  have hB : 0<B := by
    have hh : 0≤∑k,C k := Finset.sum_nonneg (fun k _=>(hC k).le)
    dsimp [B];linarith only [hh]
  have hCB (k : Fin (N+1)) : C k≤B := by
    have hh := Finset.single_le_sum (fun i _=>(hC i).le) (Finset.mem_univ k)
    dsimp [B];linarith only [hh]
  obtain ⟨D,hD,hd⟩ := SinhShellCutoffJets.exists_bound N
  refine ⟨2^N*D*B,by positivity,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ L r S a hσ hs hΔ hDT hbt hL hr hS ha w
  by_cases hw : w∈Icc (1/2:ℝ) 2
  · have hf := contDiff_physical χ j l m σ hs hΔ (by nlinarith only [hΔ,hDT] : Δ≤T)
      hbt.le (by linarith only [hL] : 0<L) Y₁ Y₂ r a
    have hbody (k : ℕ)(hk : k≤N) :
        ‖iteratedFDeriv ℝ k (physical χ j l m σ s T Δ b Y₁ Y₂ L r a) w‖≤
          B*(L/2)^(-3/2:ℝ)/(1+|Δ*r*w|)^M := by
      let i : Fin (N+1) := ⟨k,by omega⟩
      exact (hb i χ σ s T Δ b Y₁ Y₂ L r a hσ hs hΔ hDT hbt hL hr ha w hw).trans (by gcongr;exact hCB i)
    have hsum : (∑i∈Finset.range (N+1),(N.choose i:ℝ))=2^N := by exact_mod_cast Nat.sum_range_choose N
    have hj := norm_iteratedFDeriv_mul_le (SinhShellCutoff.smooth S) hf w (n:=N) (by simp)
    change ‖iteratedFDeriv ℝ N (retained χ j l m σ s T Δ b Y₁ Y₂ L r S a) w‖≤_ at hj
    apply hj.trans
    calc
      _ ≤ ∑i∈Finset.range (N+1),(N.choose i:ℝ)*D*(B*(L/2)^(-3/2:ℝ)/(1+|Δ*r*w|)^M) := by
        apply Finset.sum_le_sum
        intro i hi
        gcongr
        · exact hd S hS i (by have := Finset.mem_range.mp hi;omega) w
        · exact hbody (N-i) (by omega)
      _ = _ := by simp_rw [mul_assoc];rw [←Finset.sum_mul,hsum];ring
  · have hz : iteratedFDeriv ℝ N (retained χ j l m σ s T Δ b Y₁ Y₂ L r S a) w=0 := by
      by_contra hn
      exact hw (support χ j l m σ s T Δ b Y₁ Y₂ L r S a (support_iteratedFDeriv_subset N hn))
    rw [hz,norm_zero]
    positivity

end DirichletWeylBound.AdmissibleShortSinhRetainedJets
