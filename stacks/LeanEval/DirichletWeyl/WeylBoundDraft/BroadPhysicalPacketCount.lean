module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalProfileDyadic
public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadFourCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BroadPhysicalPacketCount
open Complex Real Set ProductMellin PhysicalProfileDyadic

/-- Keep only packets whose literal broad-cutoff weight is nonzero somewhere.
This removes no nonzero continuous profile and is independent of the chosen large K. -/
def relevant (N : Fin 4 → ℕ) (K : ℕ) : Finset (Index 4) := by
  classical
  exact (packets 4 K).filter (fun k => ∃x : Space 4,weight k x*BroadFourCutoff.value N x≠0)

lemma mem_relevant {N : Fin 4 → ℕ} {K : ℕ} {k : Index 4} :
    k∈relevant N K ↔ k∈packets 4 K ∧ ∃x : Space 4,weight k x*BroadFourCutoff.value N x≠0 := by
  classical
  simp [relevant]

lemma scale_upper {N : Fin 4 → ℕ} {k : Index 4} {x : Space 4}
    (hx : weight k x*BroadFourCutoff.value N x≠0) (i : Fin 4) :
    scales k i≤4*((N i:ℝ)+1) := by
  have hp : packet (fun y => (BroadFourCutoff.value N y:ℂ)) k x≠0 := by
    simpa only [packet,←Complex.ofReal_mul,Complex.ofReal_ne_zero] using hx
  have hw := support_scales (fun y => (BroadFourCutoff.value N y:ℂ)) k hp i
  have hb := BroadFourCutoff.support N (mul_ne_zero_iff.mp hx).2 i
  linarith [hw.1,hb.2]

lemma index_lt {N : Fin 4 → ℕ} {k : Index 4} {x : Space 4}
    (hx : weight k x*BroadFourCutoff.value N x≠0) (i : Fin 4) : k i<8*(N i+1) := by
  have hs := scale_upper hx i
  have hp : (k i:ℝ)<(2:ℝ)^(k i) := by exact_mod_cast (Nat.lt_two_pow_self (n:=k i))
  have hk : (k i:ℝ)<8*((N i:ℝ)+1) := by dsimp [scales] at hs;linarith
  exact_mod_cast hk

/-- A concrete coordinate box contains every relevant index, independent of K. -/
lemma subset_box (N : Fin 4 → ℕ) (K : ℕ) :
    relevant N K⊆Fintype.piFinset (fun i => Finset.range (8*(N i+1))) := by
  classical
  intro k hk
  obtain ⟨_,x,hx⟩ := mem_relevant.mp hk
  simp only [Fintype.mem_piFinset,Finset.mem_range]
  exact index_lt hx

lemma card_le (N : Fin 4 → ℕ) (K : ℕ) : (relevant N K).card≤∏i,8*(N i+1) := by
  classical
  have h := Finset.card_le_card (subset_box N K)
  simpa only [Fintype.card_piFinset,Finset.card_range] using h

/-- A packet omitted by relevance has literally zero broad weight everywhere. -/
lemma weight_zero_of_notMem {N : Fin 4 → ℕ} {K : ℕ} {k : Index 4}
    (hk : k∈packets 4 K) (hn : k∉relevant N K) (x : Space 4) :
    weight k x*BroadFourCutoff.value N x=0 := by
  by_contra h
  exact hn (mem_relevant.mpr ⟨hk,x,h⟩)

/-- The real-part dilation factor has a uniform polynomial scale bound on every
relevant packet; no artificial upper bound on the arbitrary partition cutoff K is used. -/
lemma factor_le {N : Fin 4 → ℕ} {K : ℕ} {k : Index 4} (hk : k∈relevant N K)
    (σ : Fin 4 → ℝ) (hσ0 : ∀i,0≤σ i) (hσ2 : ∀i,σ i≤2) :
    (∏i,(scales k i)^(σ i))≤∏i,(4*((N i:ℝ)+1))^2 := by
  obtain ⟨_,x,hx⟩ := mem_relevant.mp hk
  apply Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (scales_pos k i).le _)
  intro i _
  have hb : 1≤4*((N i:ℝ)+1) := by nlinarith [show (0:ℝ)≤N i from Nat.cast_nonneg (N i)]
  calc
    _ ≤ (4*((N i:ℝ)+1))^(σ i) := Real.rpow_le_rpow (scales_pos k i).le (scale_upper hx i) (hσ0 i)
    _ ≤ (4*((N i:ℝ)+1))^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hb (hσ2 i)
    _ = _ := Real.rpow_two _

end DirichletWeylBound.BroadPhysicalPacketCount
