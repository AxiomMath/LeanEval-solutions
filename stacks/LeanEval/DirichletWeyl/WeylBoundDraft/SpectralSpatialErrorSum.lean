module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralSpatialErrorBlock
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralPhysicalSum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
namespace DirichletWeylBound.SpectralSpatialErrorSum
open HOctantPoisson
open NonoscillatoryDyadicAssembly (Index primal dual modulus)

/-- The true theta-weighted remainder mass over every actual band, octant, sign and dyadic index. -/
def mass (inside : Bool) (R P : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (S : Finset Index) : ℝ :=
  ∑ v∈S, SpectralSpatialErrorBlock.mass inside R P χ T d (primal v) (dual v) (modulus v)

def error (inside : Bool) (R P : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (S : Finset Index) : ℂ :=
  ∑ v∈S, SpectralSpatialErrorBlock.block inside R P χ T d (primal v) (dual v) (modulus v)

lemma norm_error_le_mass (inside : Bool) (R P : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (S : Finset Index) :
    ‖error inside R P χ T d S‖≤mass inside R P χ T d S :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v _ => SpectralSpatialErrorBlock.norm_block_le_mass inside R P χ T d (primal v) (dual v) (modulus v)))

/-- Any conductor saving follows from a fixed expansion order selected before every physical parameter.
The arithmetic and lattice/dyadic counts are proved internally, without a prime-field cancellation premise. -/
theorem exists_conductor_saving (R : ℕ) {L κ B : ℝ} (hL : 0≤L) (hκ : 0<κ) :
    ∃ N : ℕ, ∃ K : ℝ, 0<K ∧ 7*L+3+B≤κ*((N : ℝ)+2) ∧ ∀ (q : ℕ) [NeZero q], 2≤q →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ T d : ℝ, 1≤T → T≤q → 0<d →
      ∀ S : Finset Index, (∀ v∈S, ∀ i, (2 : ℝ)^(v i)≤(q : ℝ)^L) →
        (∀ v∈S, SpectralPhysicalSum.largeOscillation q T κ v) →
        ∀ inside : Bool, mass inside R N χ T d S≤K*(q : ℝ)^(-B) ∧ ‖error inside R N χ T d S‖≤K*(q : ℝ)^(-B) := by
  obtain ⟨N,hN⟩ := StationaryRemainderPowers.exists_order (L := L) (B := B) hκ
  obtain ⟨K,hK,hKb⟩ := SpectralSpatialErrorBlock.exists_mass_bound R N L κ hκ.le
  obtain ⟨D,hD,hDb⟩ := DyadicScaleCount.exists_card_bound 7 hL (by norm_num : (0 : ℝ)<1)
  refine ⟨N,D*K,mul_pos hD hK,hN,?_⟩
  intro q _ hq2 χ hχ T d hT hTq hd S hscale hX inside
  have hq : (1 : ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hpoint (v : Index) (hv : v∈S) :
      SpectralSpatialErrorBlock.mass inside R N χ T d (primal v) (dual v) (modulus v)≤
        K*(q : ℝ)^(7*L+2-κ*((N : ℝ)+2)) := by
    apply hKb χ hχ T d (primal v) (dual v) (modulus v) hT hTq hd
      (fun i => pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
    · intro i
      fin_cases i <;> exact hscale v hv _
    · intro i
      exact hscale v hv _
    · exact hscale v hv 6
    · exact hX v hv
  have hm : mass inside R N χ T d S≤D*K*(q : ℝ)^(-B) := by
    unfold mass
    calc
      _ ≤ ∑ _v∈S, K*(q : ℝ)^(7*L+2-κ*((N : ℝ)+2)) := Finset.sum_le_sum hpoint
      _ = (S.card : ℝ)*(K*(q : ℝ)^(7*L+2-κ*((N : ℝ)+2))) := by simp
      _ ≤ (D*(q : ℝ))*(K*(q : ℝ)^(7*L+2-κ*((N : ℝ)+2))) := by
        apply mul_le_mul_of_nonneg_right ?_ (by positivity)
        simpa only [Real.rpow_one] using hDb (q : ℝ) hq S hscale
      _ = D*K*((q : ℝ)*(q : ℝ)^(7*L+2-κ*((N : ℝ)+2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (StationaryRemainderPowers.saving hq hN) (mul_nonneg hD.le hK.le)
  exact ⟨hm,(norm_error_le_mass inside R N χ T d S).trans hm⟩

end DirichletWeylBound.SpectralSpatialErrorSum
