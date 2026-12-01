module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwCone

/-!
# ³D₄(q): twisted route P, piece A: `radFilt_tw`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.TitsSimplicity
  CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.RootSystem
open scoped commutatorElement

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)
  {s : ℤ} (hs : s = 1 ∨ s = -1) {j : Fin (Tag.rank .G2)}

theorem root_le_normalizer_FS {m : ℕ} {δ : Fin (Tag.rank .G2) → ℤ}
    (h : ∀ γ ∈ FSet s j m, ∀ x ∈ twistedRootGroup σ δ, ∀ y ∈ twistedRootGroup σ γ,
      ⁅x, y⁆ ∈ FS σ s j m) :
    twistedRootGroup σ δ ≤ Subgroup.normalizer (FS σ s j m : Set (twistedGroup σ)) :=
  le_normalizer_iSup₂ (X := twistedRootGroup σ) (P := FSet s j m) fun x hx γ hγ y hy => by
    have e : x * y * x⁻¹ = ⁅x, y⁆ * y := by rw [commutatorElement_def]; group
    rw [e]
    exact mul_mem (h γ hγ x hx y hy) (rootGroup_le_FS hγ hy)

include hσ hs in
theorem FS_zero_le_normalizer (m : ℕ) :
    FS σ s j 0 ≤ Subgroup.normalizer (FS σ s j m : Set (twistedGroup σ)) :=
  iSup₂_le fun δ hδ => root_le_normalizer_FS fun γ hγ x hx y hy => by
    have := comm_FS hσ hs hδ hγ hx hy
    rwa [Nat.zero_add] at this

include hσ hs in
theorem comm_FS_all (k l : ℕ) : ∀ x ∈ FS σ s j k, ∀ y ∈ FS σ s j l,
    ⁅x, y⁆ ∈ FS σ s j (k + l) := by
  have hN := FS_zero_le_normalizer hσ hs (j := j) (k + l)
  have step1 : ∀ δ ∈ FSet s j k, ∀ x ∈ twistedRootGroup σ δ, ∀ y ∈ FS σ s j l,
      ⁅x, y⁆ ∈ FS σ s j (k + l) := by
    intro δ hδ x hx y hy
    have hy' : y ∈ ⨆ γ ∈ FSet s j l, twistedRootGroup σ γ := hy
    exact (iSup₂_induction (C := fun y => y ∈ FS σ s j 0 ∧ ⁅x, y⁆ ∈ FS σ s j (k + l)) hy'
      (fun γ hγ y hy => ⟨FS_mono s j (Nat.zero_le l) (rootGroup_le_FS hγ hy),
        comm_FS hσ hs hδ hγ hx hy⟩)
      ⟨one_mem _, by rw [commutatorElement_one_right]; exact one_mem _⟩
      (fun y z hy hz => ⟨mul_mem hy.1 hz.1, by
        have e : ⁅x, y * z⁆ = ⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹) := by
          simp only [commutatorElement_def]; group
        rw [e]
        exact mul_mem hy.2 ((Subgroup.mem_normalizer_iff.1 (hN hy.1) _).1 hz.2)⟩)).2
  intro x hx y hy
  have hx' : x ∈ ⨆ δ ∈ FSet s j k, twistedRootGroup σ δ := hx
  exact (iSup₂_induction (C := fun x => x ∈ FS σ s j 0 ∧ ⁅x, y⁆ ∈ FS σ s j (k + l)) hx'
    (fun δ hδ x hx => ⟨FS_mono s j (Nat.zero_le k) (rootGroup_le_FS hδ hx), step1 δ hδ x hx y hy⟩)
    ⟨one_mem _, by rw [commutatorElement_one_left]; exact one_mem _⟩
    (fun g g' hg hg' => ⟨mul_mem hg.1 hg'.1, by
      have e : ⁅g * g', y⁆ = g * ⁅g', y⁆ * g⁻¹ * ⁅g, y⁆ := by
        simp only [commutatorElement_def]; group
      rw [e]
      exact mul_mem ((Subgroup.mem_normalizer_iff.1 (hN hg.1) _).1 hg'.2) hg.2⟩)).2

theorem ht_smul_single (t : ℤ) (j : Fin (Tag.rank .G2)) :
    ht (t • (Pi.single j 1 : Fin (Tag.rank .G2) → ℤ)) = t := by
  simp [ht, Pi.single_apply]

theorem lvl_smul_single (t : ℤ) (j : Fin (Tag.rank .G2)) :
    lvl j (t • (Pi.single j 1 : Fin (Tag.rank .G2) → ℤ)) = 0 := by
  have : lvl j (t • (Pi.single j 1 : Fin (Tag.rank .G2) → ℤ)) = t * lvl j (Pi.single j 1) := by
    simp [lvl]
  rw [this, lvl_single, mul_zero]

include hσ hs in
theorem levi_le_normalizer_FS {m : ℕ} (hm : 1 ≤ m) :
    Levi hσ j ≤ Subgroup.normalizer (FS σ s j m : Set (twistedGroup σ)) := by
  have hs' : -s = 1 ∨ -s = -1 := by omega
  have hpos : twistedRootGroup σ (s • (Pi.single j 1 : Fin (Tag.rank .G2) → ℤ)) ≤
      Subgroup.normalizer (FS σ s j m : Set (twistedGroup σ)) := by
    refine root_le_normalizer_FS fun γ hγ x hx y hy => ?_
    have h0 : s • (Pi.single j 1 : Fin (Tag.rank .G2) → ℤ) ∈ FSet s j 0 := by
      refine ⟨isRoot_smul_single s hs j, ?_, ?_⟩
      · rw [ht_smul_single]; rcases hs with rfl | rfl <;> norm_num
      · rw [lvl_smul_single]; simp
    have := comm_FS hσ hs h0 hγ hx hy
    rwa [Nat.zero_add] at this
  have hneg : twistedRootGroup σ ((-s) • (Pi.single j 1 : Fin (Tag.rank .G2) → ℤ)) ≤
      Subgroup.normalizer (FS σ s j m : Set (twistedGroup σ)) :=
    root_le_normalizer_FS fun γ hγ x hx y hy => comm_opp hσ hs hm hγ hx hy
  have hT : (⨆ k, hHat σ k) ≤ Subgroup.normalizer (FS σ s j m : Set (twistedGroup σ)) :=
    le_normalizer_iSup₂ (X := twistedRootGroup σ) (P := FSet s j m) fun x hx γ hγ y hy => by
      have hγ' : γ ∈ (twistedDatum σ).roots := by rw [twistedDatum_roots]; exact hγ.1
      exact rootGroup_le_FS hγ ((Subgroup.mem_normalizer_iff.mp
        (iSup_le_normalizer_rootGroup (twistedDatum_isCTGroupDatum σ hσ) hγ' hx) y).mp hy)
  refine sup_le (A.range_le_of_gen _ _ (fun a => ?_) (fun a => ?_)) ((A.tor_le_hHat hσ).trans hT)
  · have hx : rho hσ j (uSL a) ∈ twistedRootGroup σ (Pi.single j 1) := A.xx_mem_root hσ j a
    rcases hs with rfl | rfl
    · exact hpos (by simpa using hx)
    · exact hneg (by simpa using hx)
  · have hy : rho hσ j (vSL a) ∈ twistedRootGroup σ (-Pi.single j 1) := A.yy_mem_root hσ j a
    rcases hs with rfl | rfl
    · exact hneg (by simpa using hy)
    · exact hpos (by simpa using hy)

include hs in
theorem FSet_one_eq : FSet s j 1 =
    {β | IsRoot .G2 β ∧ 0 < s * ht β ∧ β ≠ s • Pi.single j 1} := by
  ext β
  constructor
  · rintro ⟨hr, hh, hl⟩
    refine ⟨hr, hh, fun h => ?_⟩
    rw [h, lvl_smul_single] at hl
    simp at hl
  · rintro ⟨hr, hh, hne⟩
    obtain ⟨h1, h2, h3⟩ := root_facts_s j hs hr
    refine ⟨hr, hh, ?_⟩
    have := (h1 hh).1
    by_contra hlt
    exact hne (h3 hh (by push_cast at hlt; omega))

theorem RadGe_eq (j : Fin (Tag.rank .G2)) (k : ℕ) : RadGe (σ := σ) j k = FS σ 1 j k := by
  have : {β : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 β ∧ 0 < ht β ∧ (k : ℤ) ≤ lvl j β} =
      FSet 1 j k := by ext β; simp [FSet]
  rw [RadGe, FS, this]

theorem NegRadGe_eq (j : Fin (Tag.rank .G2)) (k : ℕ) :
    NegRadGe (σ := σ) j k = FS σ (-1) j k := by
  have : {β : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 β ∧ ht β < 0 ∧ (k : ℤ) ≤ -lvl j β} =
      FSet (-1) j k := by ext β; simp [FSet]
  rw [NegRadGe, FS, this]

theorem Rad_eq_FS (j : Fin (Tag.rank .G2)) : Rad (σ := σ) j = FS σ 1 j 1 := by
  have := FSet_one_eq (s := 1) (j := j) (Or.inl rfl)
  rw [FS, this]
  simp [Rad]

theorem NegRad_eq_FS (j : Fin (Tag.rank .G2)) : NegRad (σ := σ) j = FS σ (-1) j 1 := by
  have := FSet_one_eq (s := -1) (j := j) (Or.inr rfl)
  rw [FS, this]
  simp [NegRad]

/-- The concrete level filtrations are `RadFilt`s (relative G₂: levels at most 3). -/
theorem radFilt_tw (j : Fin (Tag.rank .G2)) :
    (∃ h : RadFilt (Rad (σ := σ) j) (Levi hσ j), h.F = RadGe j) ∧
      ∃ h : RadFilt (NegRad (σ := σ) j) (Levi hσ j), h.F = NegRadGe j := by
  have e1 : RadGe (σ := σ) j = FS σ 1 j := funext (RadGe_eq j)
  have e2 : NegRadGe (σ := σ) j = FS σ (-1) j := funext (NegRadGe_eq j)
  refine ⟨⟨{ F := RadGe j
             first := by rw [e1, Rad_eq_FS]
             last := by rw [e1]; exact FS_four (Or.inl rfl) j
             anti := fun k => by rw [e1]; exact FS_mono 1 j (Nat.le_succ k)
             comm := fun k l x hx y hy => by
               rw [e1] at hx hy ⊢; exact comm_FS_all hσ (Or.inl rfl) k l x hx y hy
             norm := fun k hk => by rw [e1]; exact levi_le_normalizer_FS hσ (Or.inl rfl) hk },
    rfl⟩, ⟨{ F := NegRadGe j
             first := by rw [e2, NegRad_eq_FS]
             last := by rw [e2]; exact FS_four (Or.inr rfl) j
             anti := fun k => by rw [e2]; exact FS_mono (-1) j (Nat.le_succ k)
             comm := fun k l x hx y hy => by
               rw [e2] at hx hy ⊢; exact comm_FS_all hσ (Or.inr rfl) k l x hx y hy
             norm := fun k hk => by rw [e2]; exact levi_le_normalizer_FS hσ (Or.inr rfl) hk },
    rfl⟩⟩

end CFSG.LeanEval.Ore.TrialityD4Core
