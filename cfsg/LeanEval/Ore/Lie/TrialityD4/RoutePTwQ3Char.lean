module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Conj
public import CFSG.Blueprint.ChevalleyRoots

/-!
# ³D₄(3) route P: characters on the level layers and fixed-point-freeness over `L`

Level = coefficient at `α₂` (`wN`).  The roots of level `≥ 1` are `α₂ + Σ_{i∈S} αᵢ`
(`S ⊆ {0,1,3}`) and the highest root.  On them, `t = tor4 (-1) (-a₀) (-a₁) (-a₃)` acts by
`d₀ d₁ d₃` with `dᵢ ∈ {aᵢ, -aᵢ⁻¹}`, resp. by `-1` (`chi_level_ne_one`).  Hence
(`fpf_L`) `h₂(-1) psi₀(B₀) psi₁(B₁) psi₃(B₃)` (conjugate to `t`) centralises no `y ≠ 1` of
`UW L (±wN) 1`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Adjoint CFSG.LieType.Steinberg.TwistedD4 CFSG.LeanEval.Ore.TrialityD4Core.UW
  CFSG.LieType.Steinberg.CentralExt.TrialityClosed

variable {L : Type} [Field L]

local notation "hh" => torusElement d4 L

/-- the level: coefficient at the central node -/
@[expose] def wN : (Fin d4.rank → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ => ℤ) (nd 2)

theorem wN_apply (α : Fin d4.rank → ℤ) : wN α = α (nd 2) := rfl

theorem roots_wN_le : ∀ w ∈ rootFinset Tag.D4, w (nd 2) ≤ 2 ∧ -2 ≤ w (nd 2) := by
  decide +kernel

theorem roots_level : ∀ w ∈ rootFinset Tag.D4, 1 ≤ w (nd 2) →
    (w (nd 0), w (nd 1), w (nd 2), w (nd 3)) ∈ ({(0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0),
      (0, 0, 1, 1), (1, 1, 1, 0), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1), (1, 1, 2, 1)} :
      Finset (ℤ × ℤ × ℤ × ℤ)) := by
  decide +kernel

theorem chi4_neg (s2 s0 s1 s3 : Lˣ) (α : Fin d4.rank → ℤ) :
    chi4 s2 s0 s1 s3 (-α) = (chi4 s2 s0 s1 s3 α)⁻¹ := by
  rw [chi4_eval, chi4_eval]
  simp only [Pi.neg_apply, mul_inv, ← zpow_neg]
  congr 2 <;> ring_nf

/-- the eight fixed-point-free products -/
@[expose] def FpfTriple (a0 a1 a3 : Lˣ) : Prop :=
  ∀ d0 ∈ ({a0, -a0⁻¹} : Set Lˣ), ∀ d1 ∈ ({a1, -a1⁻¹} : Set Lˣ), ∀ d3 ∈ ({a3, -a3⁻¹} : Set Lˣ),
    d0 * d1 * d3 ≠ 1

theorem chi_level_ne_one (h2 : (2 : L) ≠ 0) {a0 a1 a3 : Lˣ} (ha : FpfTriple a0 a1 a3)
    {α : Fin d4.rank → ℤ} (hα : IsRoot d4 α) (h1 : 1 ≤ α (nd 2)) :
    chi4 (-1) (-a0) (-a1) (-a3) α ≠ 1 := by
  have hl := roots_level α (mem_rootFinset.2 hα) h1
  have m : ∀ {x y : Lˣ} {S : Set Lˣ}, x = y → y ∈ S → x ∈ S := fun h hy => h ▸ hy
  have hn1 : (-1 : Lˣ) ≠ 1 := fun h => h2 (by
    have := congrArg (fun u : Lˣ => (u : L)) h
    simp at this
    linear_combination -this)
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hl
  rcases hl with ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ |
    ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ <;>
    rw [chi4_vals e0 e1 e2 e3] <;> norm_num
  all_goals first
    | exact hn1
    | intro h
      first
      | (refine ha _ (Or.inl rfl) _ (Or.inl rfl) _ (Or.inl rfl) ?_; simpa using h)
      | (refine ha _ (Or.inl rfl) _ (Or.inl rfl) _ (Or.inr rfl) ?_; simpa using h)
      | (refine ha _ (Or.inl rfl) _ (Or.inr rfl) _ (Or.inl rfl) ?_; simpa using h)
      | (refine ha _ (Or.inl rfl) _ (Or.inr rfl) _ (Or.inr rfl) ?_; simpa using h)
      | (refine ha _ (Or.inr rfl) _ (Or.inl rfl) _ (Or.inl rfl) ?_; simpa using h)
      | (refine ha _ (Or.inr rfl) _ (Or.inl rfl) _ (Or.inr rfl) ?_; simpa using h)
      | (refine ha _ (Or.inr rfl) _ (Or.inr rfl) _ (Or.inl rfl) ?_; simpa using h)
      | (refine ha _ (Or.inr rfl) _ (Or.inr rfl) _ (Or.inr rfl) ?_; simpa using h)

theorem chi_ne_one (h2 : (2 : L) ≠ 0) {a0 a1 a3 : Lˣ} (ha : FpfTriple a0 a1 a3)
    {α : Fin d4.rank → ℤ} (hα : IsRoot d4 α) (h0 : α (nd 2) ≠ 0) :
    chi4 (-1) (-a0) (-a1) (-a3) α ≠ 1 := by
  rcases lt_or_gt_of_ne h0 with h | h
  · have := chi_level_ne_one h2 ha (CFSG.LieType.Chevalley.IsRoot.neg hα)
      (by rw [Pi.neg_apply]; omega)
    rwa [chi4_neg, ne_eq, inv_eq_one] at this
  · exact chi_level_ne_one h2 ha hα h

/-- **Fixed-point-freeness over `L`.** -/
theorem fpf_L [Finite L] (h2 : (2 : L) ≠ 0) {μ : Lˣ} (hμ : μ * μ = -1)
    {B0 B1 B3 Q0 Q1 Q3 : Matrix.SpecialLinearGroup (Fin 2) L} {ν0 ν1 ν3 : Lˣ}
    (h0 : HSL μ * B0 = Q0 * HSL ν0 * Q0⁻¹) (h1 : HSL μ * B1 = Q1 * HSL ν1 * Q1⁻¹)
    (h3 : HSL μ * B3 = Q3 * HSL ν3 * Q3⁻¹)
    (ha : FpfTriple (-(μ⁻¹ * ν0)) (-(μ⁻¹ * ν1)) (-(μ⁻¹ * ν3)))
    (e : (Fin d4.rank → ℤ) →+ ℤ) (he : e = wN ∨ e = -wN) :
    ∀ y ∈ UW L e 1, (hh (nd 2) (-1) * (psi d4 L (nd 0) B0 * psi d4 L (nd 1) B1 *
      psi d4 L (nd 3) B3)) * y = y * (hh (nd 2) (-1) * (psi d4 L (nd 0) B0 *
      psi d4 L (nd 1) B1 * psi d4 L (nd 3) B3)) → y = 1 := by
  rw [conj_tor4 hμ h0 h1 h3]
  generalize hPdef : psi d4 L (nd 0) Q0 * psi d4 L (nd 1) Q1 * psi d4 L (nd 3) Q3 = P
  intro y hy hc
  have he0 : ∀ a : Fin d4.rank, a ≠ nd 2 → e (Pi.single a 1) = 0 := fun a ha' => by
    have : (Pi.single a 1 : Fin d4.rank → ℤ) (nd 2) = 0 := Pi.single_eq_of_ne' ha' 1
    rcases he with rfl | rfl
    · rw [wN_apply, this]
    · rw [AddMonoidHom.neg_apply, wN_apply, this, neg_zero]
  subst hPdef
  have hP : psi d4 L (nd 0) Q0 * psi d4 L (nd 1) Q1 * psi d4 L (nd 3) Q3 ∈ Subgroup.normalizer (UW L e 1 : Set (adjointGroup d4 L)) :=
    mul_mem (mul_mem (psi_mem_normalizer e le_rfl _ (he0 _ n0) Q0)
      (psi_mem_normalizer e le_rfl _ (he0 _ n1) Q1)) (psi_mem_normalizer e le_rfl _ (he0 _ n3) Q3)
  generalize psi d4 L (nd 0) Q0 * psi d4 L (nd 1) Q1 * psi d4 L (nd 3) Q3 = P at hP hc
  have hy' : P⁻¹ * y * P ∈ UW L e 1 := by
    have := (Subgroup.mem_normalizer_iff.1 (inv_mem hP) y).1 hy
    rwa [inv_inv] at this
  have hchar := tor4_char (-1) (μ⁻¹ * ν0) (μ⁻¹ * ν1) (μ⁻¹ * ν3)
  generalize tor4 (-1) (μ⁻¹ * ν0) (μ⁻¹ * ν1) (μ⁻¹ * ν3) = t at hc hchar
  have hcomm : t * (P⁻¹ * y * P) = (P⁻¹ * y * P) * t := by
    calc t * (P⁻¹ * y * P) = P⁻¹ * (P * t * P⁻¹ * y) * P := by group
      _ = P⁻¹ * (y * (P * t * P⁻¹)) * P := by rw [hc]
      _ = _ := by group
  have hmax : ∀ α, IsRoot d4 α → e α ≤ 3 := fun α hα => by
    obtain ⟨h1', h2'⟩ := roots_wN_le α (mem_rootFinset.2 hα)
    rcases he with rfl | rfl
    · rw [wN_apply]; omega
    · rw [AddMonoidHom.neg_apply, wN_apply]; omega
  have key := cent_UW e hmax hchar (fun α hα hw => by
    have hne : α (nd 2) ≠ 0 := by
      rcases he with rfl | rfl
      · rw [wN_apply] at hw; omega
      · rw [AddMonoidHom.neg_apply, wN_apply] at hw; omega
    have := chi_ne_one h2 ha hα hne
    rw [neg_neg, neg_neg, neg_neg] at this
    exact fun h => this (Units.ext h)) _ hy' hcomm
  calc y = P * (P⁻¹ * y * P) * P⁻¹ := by group
    _ = 1 := by rw [key]; group

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
