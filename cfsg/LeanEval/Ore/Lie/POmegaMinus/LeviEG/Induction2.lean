module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Final
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.StepGen

/-!
# Levi induction on non-scalar elements

`NFull m`: every non-scalar element of `Ω_m` is a commutator in `Ω_m`.  Scalars never need to be
commutators: they are trivial in the projective group.  The only scalar Levi block that occurs is
`1` (trivial) or `-1` (`negBlock`, proved separately by a torus-twisted Levi–EG step).
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.LeanEval.Ore.SU3 CFSG.Open

variable {K : Type} [Field K]

/-- Every non-scalar element of `Ω_m` is a commutator in `Ω_m`. -/
@[expose] def NFull (m : ℕ) (K : Type) [Field K] (b c : K) : Prop :=
  ∀ g ∈ OmegaM m K b c, g ∉ StatedScalars (Idx m) K → IsCommIn (OmegaM m K b c) g

/-- Scalar isometries are `±1`. -/
theorem scalar_isometry_eq {m : ℕ} (hm : 1 ≤ m) (b c : K) {G : GL (Idx m) K}
    (hG : G ∈ IsoG (Q m K b c)) (hs : G ∈ StatedScalars (Idx m) K) :
    G = 1 ∨ G = -1 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨u, rfl⟩ := hs
  have hv := hG (shp (0 : Fin (m' + 1)) 1 1 0 0)
  have hmat : ((Matrix.GeneralLinearGroup.scalar (Idx (m' + 1)) u : GL (Idx (m' + 1)) K) :
      Matrix (Idx (m' + 1)) (Idx (m' + 1)) K) = Matrix.scalar _ (u : K) := rfl
  rw [hmat] at hv
  have e : Matrix.mulVec (Matrix.scalar (Idx (m' + 1)) (u : K)) (shp (0 : Fin (m' + 1)) 1 1 0 0) =
      (u : K) • shp (0 : Fin (m' + 1)) 1 1 0 0 := by
    ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  rw [e, Q_smul, Q_shp] at hv
  have h1 : u = 1 ∨ u = -1 := by simpa using hv
  rcases h1 with rfl | rfl
  · left; simp
  · right
    ext1
    simp [hmat]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]

/-- Inductive step on non-scalar elements. `hNegB` handles the Levi block `-1`. -/
theorem nfull_succ [Finite K] {m : ℕ} (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (hq : 4 * m + 6 ≤ Nat.card K) (hm : 1 ≤ m)
    (hS : ∀ M : GL (Idx m) K, M ∈ Iso m K b c → embGL0 m K M ∈ OmegaM (m + 1) K b c →
      M ∈ OmegaM m K b c)
    (hNegB : 4 * m + 6 ≤ Nat.card K → ∀ {w₁ w₂ : Idx (m + 1) → K} (h₁ : IsW w₁) (h₂ : IsW w₂),
      (-1 : GL (Idx m) K) ∈ OmegaM m K b c →
      IsCommIn (OmegaM (m + 1) K b c) (zlow b c w₁ h₁ * embGL0 m K (-1) * zup b c w₂ h₂))
    (IH : NFull m K b c) : NFull (m + 1) K b c := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  intro g hg hgs
  have hK3 : 3 ≤ Nat.card K := by omega
  obtain ⟨β, hβ⟩ := exists_ne_one_unit hK3
  have hgI : g ∈ IsoG (Q (m' + 1 + 1) K b c) := isoG_of_iso' b c (omega_le_iso _ b c hg)
  obtain ⟨k, hk, hpiv⟩ := pivot_exists b c hbc hK3 hm g hgI hgs
  have hkI : k ∈ Iso (m' + 1 + 1) K b c := iso_of_isoG' b c hk
  have hg' : k * g * k⁻¹ ∈ OmegaM (m' + 1 + 1) K b c := conj_mem_omega _ K b c hkI hg
  have hg'I : k * g * k⁻¹ ∈ IsoG (Q (m' + 1 + 1) K b c) :=
    isoG_of_iso' b c (omega_le_iso _ b c hg')
  obtain ⟨w₁, w₂, h₁, h₂, G, hG, hdec⟩ := levi_step b c hg'I hpiv
  have hGI : G ∈ Iso (m' + 1) K b c := iso_of_isoG' b c hG
  have hlow : zlow b c w₁ h₁ ∈ OmegaM (m' + 1 + 1) K b c := zlow_mem_omega b c β hβ h₁
  have hup : zup b c w₂ h₂ ∈ OmegaM (m' + 1 + 1) K b c := zup_mem_omega b c β hβ h₂
  have hemb : embGL0 (m' + 1) K G ∈ OmegaM (m' + 1 + 1) K b c := by
    have e : embGL0 (m' + 1) K G =
        (zlow b c w₁ h₁)⁻¹ * (k * g * k⁻¹) * (zup b c w₂ h₂)⁻¹ := by
      rw [hdec]; group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hlow) hg')
      (Subgroup.inv_mem _ hup)
  have hGΩ : G ∈ OmegaM (m' + 1) K b c := hS G hGI hemb
  have hfin : IsCommIn (OmegaM (m' + 1 + 1) K b c) (k * g * k⁻¹) := by
    by_cases hGs : G ∈ StatedScalars (Idx (m' + 1)) K
    · rcases scalar_isometry_eq hm b c hG hGs with rfl | rfl
      · -- block `1`
        obtain ⟨μ, n1, n2⟩ := exists_mu_iso b c hbc
          (isoG_of_iso' b c (omega_le_iso _ b c (one_mem (OmegaM (m' + 1) K b c)))) hq
        have := step_comm b c β hβ 1 1 (one_mem _) (one_mem _) μ n1 n2 h₁ h₂
        simpa [hdec] using this
      · rw [hdec]; exact hNegB hq h₁ h₂ hGΩ
    · obtain ⟨a, ha, k', hk', hab⟩ := IH G hGΩ hGs
      obtain ⟨μ, n1, n2⟩ := exists_mu_iso b c hbc
        (isoG_of_iso' b c (omega_le_iso _ b c ha)) hq
      have := step_comm b c β hβ a k' ha hk' μ n1 n2 h₁ h₂
      rw [hab, ← hdec] at this
      exact this
  exact isComm_conj_iso b c hkI hfin

end CFSG.LeanEval.Ore.OmegaMinus
