module

public import LeanEval.Ore.Lie.F4.AdjointRegular
public import LeanEval.Ore.Lie.F4.GaussStep2Core
public import LeanEval.Ore.Lie.F4.GaussCell
public import CFSG.Adapters.TauCetiExceptional.BigCellOp
public import CFSG.Adapters.TauCetiExceptional.BigCellBruhat
public import CFSG.LieType.Chevalley.IntrinsicSimplePairs
public import CFSG.LieType.Chevalley.ChevalleySplitBN

/-!
# Generic Gauss decomposition up to conjugacy in `AdjointQuotient τ K`

Cell criterion (proved): `bigCellMat cm 1 cp = natMat g` ⇒ `g ∈ negUnipotent * posUnipotent`.
Core (sorried, two pieces): every non-central `g` has a conjugate in the big cell with trivial
torus part.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell

variable {τ : Tag} {K : Type} [Field K]

theorem charDiag_one : (charDiag (τ := τ) (R := K) (fun _ => 1)) = 1 := by
  ext i j
  simp [charDiag, Matrix.diagonal_apply, Matrix.one_apply]

/-- Cell criterion with trivial torus part. -/
theorem mem_neg_mul_pos_of_bigCellMat {g : (Module.End K (RootModule τ K))ˣ}
    (cm cp : Fin (nPos τ) → K) (h : bigCellMat cm (fun _ => 1) cp = natMat τ K (g : Module.End K (RootModule τ K))) :
    ∃ v ∈ negUnipotent τ K, ∃ u ∈ posUnipotent τ K, g = v * u := by
  refine ⟨_, conj_mem_negUnipotent (uProd_mem_posUnipotent cm), _, uProd_mem_posUnipotent cp, ?_⟩
  apply Units.ext
  apply (natMat τ K).injective
  rw [← h, bigCellMat, charDiag_one, mul_one]
  simp [Units.val_mul]

/-- STEP 1: proved in `GaussCell`. -/
theorem exists_conj_bigCellDet_ne :
    ∃ q₀ : ℕ, ∀ (K : Type) [Field K] [Finite K], q₀ ≤ Nat.card K →
      ∀ g : adjointGroup τ K, g ∉ Subgroup.center (adjointGroup τ K) →
        ∃ k : adjointGroup τ K,
          bigCellDet (natMat τ K ((k * g * k⁻¹ : adjointGroup τ K).1 : Module.End K (RootModule τ K))) ≠ 0 :=
  exists_conj_bigCellDet_ne' (τ := τ)

/-- STEP 2 (sorried; to be dispatched): inside the big cell, a non-central element has a conjugate
with trivial torus part, i.e. of the form `bigCellMat cm 1 cp`.  Expected: conjugate by root
elements `x_α(s)`; the torus coordinates are affine in `s` (cf. `g₃₃ = 1` in PSU₃). -/
theorem exists_conj_bigCell_one_of_cell :
    ∃ q₀ : ℕ, ∀ (K : Type) [Field K] [Finite K], q₀ ≤ Nat.card K →
      ∀ g : adjointGroup τ K, g ∉ Subgroup.center (adjointGroup τ K) →
        bigCellDet (natMat τ K (g.1 : Module.End K (RootModule τ K))) ≠ 0 →
        ∃ (k : adjointGroup τ K) (cm cp : Fin (nPos τ) → K),
          bigCellMat cm (fun _ => 1) cp =
            natMat τ K ((k * g * k⁻¹ : adjointGroup τ K).1 : Module.End K (RootModule τ K)) := by
  obtain ⟨q₁, h2⟩ := exists_conj_cell_simple_ne (τ := τ)
  obtain ⟨q₂, h1⟩ := exists_conj_bigCell_one_of_simple_ne (τ := τ)
  refine ⟨max q₁ q₂, fun K _ _ hK g hg hc => ?_⟩
  obtain ⟨k₁, cm, cp, a, hs, hm⟩ := h2 K (le_trans (le_max_left _ _) hK) g hg hc
  obtain ⟨k₂, cm', cp', h⟩ := h1 K (le_trans (le_max_right _ _) hK) (k₁ * g * k₁⁻¹) cm cp a hs hm
  exact ⟨k₂ * k₁, cm', cp', by simpa [mul_assoc] using h⟩

theorem exists_conj_bigCell_one :
    ∃ q₀ : ℕ, ∀ (K : Type) [Field K] [Finite K], q₀ ≤ Nat.card K →
      ∀ g : adjointGroup τ K, g ∉ Subgroup.center (adjointGroup τ K) →
        ∃ (k : adjointGroup τ K) (cm cp : Fin (nPos τ) → K),
          bigCellMat cm (fun _ => 1) cp =
            natMat τ K ((k * g * k⁻¹ : adjointGroup τ K).1 : Module.End K (RootModule τ K)) := by
  obtain ⟨q₁, h1⟩ := exists_conj_bigCellDet_ne (τ := τ)
  obtain ⟨q₂, h2⟩ := exists_conj_bigCell_one_of_cell (τ := τ)
  refine ⟨max q₁ q₂, fun K _ _ hK g hg => ?_⟩
  obtain ⟨k₁, hk₁⟩ := h1 K (le_trans (le_max_left _ _) hK) g hg
  have hg' : k₁ * g * k₁⁻¹ ∉ Subgroup.center (adjointGroup τ K) := fun h => hg (by
    have e : g = k₁ * g * k₁⁻¹ := by
      have e1 : g = k₁⁻¹ * (k₁ * g * k₁⁻¹) * k₁ := by group
      have e2 := Subgroup.mem_center_iff.1 h k₁⁻¹
      calc g = k₁⁻¹ * (k₁ * g * k₁⁻¹) * k₁ := e1
        _ = (k₁⁻¹ * (k₁ * g * k₁⁻¹)) * k₁ := rfl
        _ = ((k₁ * g * k₁⁻¹) * k₁⁻¹) * k₁ := by rw [e2]
        _ = _ := by group
    rw [e]; exact h)
  obtain ⟨k₂, cm, cp, h⟩ := h2 K (le_trans (le_max_right _ _) hK) _ hg' hk₁
  exact ⟨k₂ * k₁, cm, cp, by simpa [mul_assoc] using h⟩

/-- Gauss decomposition up to conjugacy in the adjoint quotient (`V * U` order). -/
theorem adj_gauss_VU :
    ∃ q₀ : ℕ, ∀ (K : Type) [Field K] [Finite K], q₀ ≤ Nat.card K →
      ∀ g : AdjointQuotient τ K, ∃ k : AdjointQuotient τ K, ∃ x ∈ adjV τ K, ∃ z ∈ adjU τ K,
        k * g * k⁻¹ = x * z := by
  obtain ⟨q₀, hq⟩ := exists_conj_bigCell_one (τ := τ)
  refine ⟨q₀, fun K _ _ hK g => ?_⟩
  induction g using QuotientGroup.induction_on with
  | H g =>
  by_cases hg : g ∈ Subgroup.center (adjointGroup τ K)
  · refine ⟨1, 1, one_mem _, 1, one_mem _, ?_⟩
    have : (QuotientGroup.mk g : AdjointQuotient τ K) = 1 := (QuotientGroup.eq_one_iff g).2 hg
    simp [this]
  · obtain ⟨k, cm, cp, h⟩ := hq K hK g hg
    obtain ⟨v, hv, u, hu, e⟩ := mem_neg_mul_pos_of_bigCellMat cm cp h
    have hvG : v ∈ adjointGroup τ K := CFSG.LieType.Chevalley.negUnipotent_le_adjointGroup hv
    have huG : u ∈ adjointGroup τ K := CFSG.LieType.Chevalley.posUnipotent_le_adjointGroup hu
    refine ⟨QuotientGroup.mk k, QuotientGroup.mk ⟨v, hvG⟩, ⟨⟨v, hvG⟩, hv, rfl⟩,
      QuotientGroup.mk ⟨u, huG⟩, ⟨⟨u, huG⟩, hu, rfl⟩, ?_⟩
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_mul]
    congr 1
    exact Subtype.ext e

/-- Same with the `U * V` order used by `commutatorSet_eq_univ_of_gauss`. -/
theorem adj_gauss_UV :
    ∃ q₀ : ℕ, ∀ (K : Type) [Field K] [Finite K], q₀ ≤ Nat.card K →
      ∀ g : AdjointQuotient τ K, ∃ k : AdjointQuotient τ K, ∃ x ∈ adjU τ K, ∃ z ∈ adjV τ K,
        k * g * k⁻¹ = x * z := by
  obtain ⟨q₀, hq⟩ := adj_gauss_VU (τ := τ)
  refine ⟨q₀, fun K _ _ hK g => ?_⟩
  obtain ⟨k, x, hx, z, hz, e⟩ := hq K hK g⁻¹
  refine ⟨k, z⁻¹, (adjU τ K).inv_mem hz, x⁻¹, (adjV τ K).inv_mem hx, ?_⟩
  have h2 : (k * g * k⁻¹)⁻¹ = x * z := by rw [← e]; group
  rw [← inv_inv (k * g * k⁻¹), h2]; group

end CFSG.LeanEval.Ore.Chev
