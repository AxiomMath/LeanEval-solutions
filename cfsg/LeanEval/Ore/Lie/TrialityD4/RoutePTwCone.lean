module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwComm
public import LeanEval.Ore.Lie.TrialityD4.FieldsA

/-!
# ³D₄(q): twisted route P, cone lemmas for the level filtration
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.TitsSimplicity
  CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.RootSystem
open scoped commutatorElement

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)
  {s : ℤ} (hs : s = 1 ∨ s = -1) {j : Fin (Tag.rank .G2)}

theorem isRoot_smul_single (t : ℤ) (ht : t = 1 ∨ t = -1) (j : Fin (Tag.rank .G2)) :
    IsRoot .G2 (t • (Pi.single j 1 : Fin (Tag.rank .G2) → ℤ)) := by
  rcases ht with rfl | rfl
  · rw [one_smul]; exact .basis j
  · rw [neg_one_smul]; exact CFSG.LieType.Chevalley.IsRoot.neg (.basis j)

include hσ hs in
theorem comm_FS {k l : ℕ} {δ γ : Fin (Tag.rank .G2) → ℤ} (hδ : δ ∈ FSet s j k)
    (hγ : γ ∈ FSet s j l) {x y : twistedGroup σ} (hx : x ∈ twistedRootGroup σ δ)
    (hy : y ∈ twistedRootGroup σ γ) : ⁅x, y⁆ ∈ FS σ s j (k + l) := by
  obtain ⟨hδr, hδh, hδl⟩ := hδ
  obtain ⟨hγr, hγh, hγl⟩ := hγ
  refine comm_gen hσ hδr hγr ?_ (S := FSet s j (k + l)) (fun a b ha hb hε => ?_) hx hy
  · intro h
    have h1 : ht δ = - ht γ := by rw [h]; simp [ht]
    have : s * ht δ = -(s * ht γ) := by rw [h1]; ring
    linarith
  · have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
    have e1 : s * ht (a • δ + b • γ) = a * (s * ht δ) + b * (s * ht γ) := by
      rw [ht_nsmul_add_nsmul]; ring
    have e2 : s * lvl j (a • δ + b • γ) = a * (s * lvl j δ) + b * (s * lvl j γ) := by
      rw [lvl_nsmul_add_nsmul]; ring
    refine ⟨hε, ?_, ?_⟩
    · rw [e1]; nlinarith
    · rw [e2]; push_cast
      have hk : (0 : ℤ) ≤ k := by positivity
      have hl : (0 : ℤ) ≤ l := by positivity
      nlinarith

include hσ hs in
theorem comm_opp {k : ℕ} (hk : 1 ≤ k) {γ : Fin (Tag.rank .G2) → ℤ} (hγ : γ ∈ FSet s j k)
    {x y : twistedGroup σ} (hx : x ∈ twistedRootGroup σ ((-s) • Pi.single j 1))
    (hy : y ∈ twistedRootGroup σ γ) : ⁅x, y⁆ ∈ FS σ s j k := by
  obtain ⟨hγr, hγh, hγl⟩ := hγ
  have hs' : -s = 1 ∨ -s = -1 := by omega
  have hl0 : lvl j (((-s) • Pi.single j 1 : Fin (Tag.rank .G2) → ℤ)) = 0 := by
    have : lvl j (((-s) • Pi.single j 1 : Fin (Tag.rank .G2) → ℤ)) = (-s) * lvl j (Pi.single j 1) := by
      simp [lvl]
    rw [this, lvl_single, mul_zero]
  refine comm_gen hσ (isRoot_smul_single (-s) hs' j) hγr ?_ (S := FSet s j k)
    (fun a b ha hb hε => ?_) hx hy
  · intro h
    have h1 : lvl j (((-s) • Pi.single j 1 : Fin (Tag.rank .G2) → ℤ)) = - lvl j γ := by
      rw [h]; simp [lvl]
    have : lvl j γ = 0 := by linarith
    have : s * lvl j γ = 0 := by rw [this, mul_zero]
    have : (1 : ℤ) ≤ k := by exact_mod_cast hk
    linarith
  · have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
    have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
    have e2 : s * lvl j (a • ((-s) • Pi.single j 1 : Fin (Tag.rank .G2) → ℤ) + b • γ) =
        b * (s * lvl j γ) := by
      rw [lvl_nsmul_add_nsmul, hl0]; ring
    have hW : (k : ℤ) ≤ s * lvl j (a • ((-s) • Pi.single j 1 : Fin (Tag.rank .G2) → ℤ) + b • γ) := by
      rw [e2]; nlinarith
    exact ⟨hε, (root_facts_s j hs hε).2.1 (by linarith), hW⟩

end CFSG.LeanEval.Ore.TrialityD4Core
