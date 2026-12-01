module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.Twisted
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Gowers.Final

/-! # Perfect case: NS12 Theorem `comm20` (Gowers trick on the sets `W(i)φ(i)`) -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

open KeyThm

/-- **NS12 Theorem `comm20`** (`t ≥ 11` blocks; the paper has `t = 10` with exponent `4/5`, and
`t(4/5) < t - 2` needs `t > 10`): products of the sets `W(i)φ(i)` cover `N`.  From `twisted_dense`
and the Gowers trick. -/
theorem comm20 (hT1 : KeyThm.TwistedQuasisimple.{u}) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ Dc : ℕ, ∀ (G : Type u) [Group G] [Finite G] (N Z : Subgroup G),
      PerfSetup N Z → ∀ (L t : ℕ), 11 ≤ t → ∀ x : Fin t → Fin L → G,
      (∀ i, Subgroup.closure (Set.range (x i)) ⊔ N = ⊤) →
      ∀ (J : Fin t → Finset (Fin L)) (p q : ℕ), 0 < p → 0 < q →
      (∀ i, ∀ j ∈ J i, p * ncomp N Z ≤ q * movedComps N Z (x i j)) →
      (∀ i, Dc * q ≤ p * (J i).card) →
      ∀ W : Fin t → Set (Fin L → N), (∀ i, (1 - δ₀) * (Nat.card N : ℝ) ^ L ≤ Nat.card (W i)) →
      ∀ κ ∈ N, ∃ a : Fin t → Fin L → N, (∀ i, a i ∈ W i) ∧
        (prodFin fun i => prodFin fun j => pcomm ((a i j : N) : G) (x i j)) = κ := by
  obtain ⟨δ₀, hδ₀, Dc, htw⟩ := twisted_dense hT1
  refine ⟨δ₀, hδ₀, Dc, ?_⟩
  intro G _ _ N Z hS L t ht x hx J p q hp hq hmov hJ W hW κ hκ
  classical
  haveI : N.Normal := hS.qmn.1
  obtain ⟨μ, hμ2, hμ, hcard⟩ := htw G N Z hS
  have hmem : ∀ i, ∀ a : Fin L → N, (prodFin fun j => pcomm ((a j : N) : G) (x i j)) ∈ N := by
    intro i a
    refine prodFin_mem N _ fun j => ?_
    have h1 := (inferInstance : N.Normal).conj_mem _ (a j).2 (x i j)⁻¹
    have := N.mul_mem (N.inv_mem (a j).2) h1
    simpa [pcomm, mul_assoc] using this
  let img : Fin t → Set G := fun i =>
    (fun a : Fin L → N => prodFin fun j => pcomm ((a j : N) : G) (x i j)) '' W i
  let X : Fin t → Set N := fun i => (Subtype.val : N → G) ⁻¹' img i
  have hXcard : ∀ i, Nat.card (X i) = Nat.card (img i) := by
    intro i
    refine Nat.card_congr ⟨fun y => ⟨y.1.1, y.2⟩, fun y => ⟨⟨y.1, ?_⟩, y.2⟩, ?_, ?_⟩
    · obtain ⟨a, -, ha⟩ := y.2
      rw [← ha]; exact hmem i a
    · intro y; rfl
    · intro y; rfl
  have hXge : ∀ i, (μ : ℝ) ^ (-(4 / 5 : ℝ)) * Nat.card N ≤ (Nat.card (X i) : ℝ) := by
    intro i
    rw [hXcard]
    exact hcard L (x i) (hx i) (J i) p q hp hq (hmov i) (hJ i) (W i) (hW i)
  have hμpos : (0 : ℝ) < μ := by exact_mod_cast (by omega : 0 < μ)
  have hμ1 : (1 : ℝ) < μ := by exact_mod_cast (by omega : 1 < μ)
  have hNpos : (0 : ℝ) < Nat.card N := by exact_mod_cast Nat.card_pos
  have hineq : Nat.card N ^ t < (∏ i, Nat.card (X i)) * μ ^ (t - 2) := by
    have hc0 : (0 : ℝ) ≤ (μ : ℝ) ^ (-(4 / 5 : ℝ)) * Nat.card N :=
      mul_nonneg (Real.rpow_nonneg hμpos.le _) hNpos.le
    have h1 : ((μ : ℝ) ^ (-(4 / 5 : ℝ)) * Nat.card N) ^ t ≤ ∏ i, (Nat.card (X i) : ℝ) := by
      calc ((μ : ℝ) ^ (-(4 / 5 : ℝ)) * Nat.card N) ^ t
          = ∏ _i : Fin t, ((μ : ℝ) ^ (-(4 / 5 : ℝ)) * Nat.card N) := by simp
        _ ≤ ∏ i, (Nat.card (X i) : ℝ) := by
          exact Finset.prod_le_prod₀ (fun _ _ => hc0) (fun i _ => hXge i)
    have h2 : (1 : ℝ) < ((μ : ℝ) ^ (-(4 / 5 : ℝ))) ^ t * (μ : ℝ) ^ (t - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hμpos.le, ← Real.rpow_natCast (μ : ℝ) (t - 2),
        ← Real.rpow_add hμpos]
      apply Real.one_lt_rpow hμ1
      rw [Nat.cast_sub (by omega)]
      have : (11 : ℝ) ≤ t := by exact_mod_cast ht
      push_cast
      nlinarith
    have h3 : (Nat.card N : ℝ) ^ t < (∏ i, (Nat.card (X i) : ℝ)) * (μ : ℝ) ^ (t - 2) := by
      have hpos : (0 : ℝ) < (Nat.card N : ℝ) ^ t := pow_pos hNpos t
      calc (Nat.card N : ℝ) ^ t = (Nat.card N : ℝ) ^ t * 1 := (mul_one _).symm
        _ < (Nat.card N : ℝ) ^ t * (((μ : ℝ) ^ (-(4 / 5 : ℝ))) ^ t * (μ : ℝ) ^ (t - 2)) :=
          mul_lt_mul_of_pos_left h2 hpos
        _ = ((μ : ℝ) ^ (-(4 / 5 : ℝ)) * Nat.card N) ^ t * (μ : ℝ) ^ (t - 2) := by ring
        _ ≤ (∏ i, (Nat.card (X i) : ℝ)) * (μ : ℝ) ^ (t - 2) :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hμpos.le _)
    exact_mod_cast h3
  obtain ⟨y, hyX, hy⟩ := Gowers.gowers_trick N μ hμ t (by omega) X hineq ⟨κ, hκ⟩
  have hsel : ∀ i, ∃ a ∈ W i, (prodFin fun j => pcomm ((a j : N) : G) (x i j)) = ((y i : N) : G) :=
    fun i => hyX i
  choose a haW ha using hsel
  refine ⟨a, haW, ?_⟩
  have : (prodFin fun i => prodFin fun j => pcomm ((a i j : N) : G) (x i j)) =
      prodFin fun i => ((y i : N) : G) := by
    congr 1; funext i; exact ha i
  rw [this]
  have h4 := map_prodFin N.subtype y
  rw [← hy] at h4
  exact h4.symm
