module

public import LeanEval.FiveTransitive.PattonSRCore
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Patton.SR

open Matrix MulAction

variable {F : Type} [Field F] [Fintype F] {r : ℕ}

/-- Right multiplication by `A`. -/
def rmul (A : Matrix (Fin r) (Fin r) F) : PP r F →+ PP r F :=
  AddMonoidHom.mk' (fun X => X * A) (fun X Y => Matrix.add_mul X Y A)

/-- `SL(r)` acts on additive subgroups of `M_{2×r}` by `A • W = {X | X A ∈ W}`. -/
@[instance_reducible] def wAct :
    MulAction (Matrix.SpecialLinearGroup (Fin r) F) (AddSubgroup (PP r F)) where
  smul A W := W.comap (rmul (A : Matrix (Fin r) (Fin r) F))
  one_smul W := by ext X; show X * ((1 : Matrix.SpecialLinearGroup (Fin r) F) : Matrix (Fin r) (Fin r) F) ∈ W ↔ _; simp
  mul_smul A B W := by
    ext X
    show X * ((A * B : Matrix.SpecialLinearGroup (Fin r) F) : Matrix (Fin r) (Fin r) F) ∈ W ↔
      (X * (A : Matrix (Fin r) (Fin r) F)) * (B : Matrix (Fin r) (Fin r) F) ∈ W
    simp [Matrix.mul_assoc]

attribute [local instance] wAct

theorem mem_wAct (A : Matrix.SpecialLinearGroup (Fin r) F) (W : AddSubgroup (PP r F)) (X : PP r F) :
    X ∈ A • W ↔ X * (A : Matrix (Fin r) (Fin r) F) ∈ W := by
  show X ∈ W.comap _ ↔ _
  rfl

variable (H : Subgroup (GS r F))

attribute [local instance] actP

theorem wAct_stab (A : Matrix.SpecialLinearGroup (Fin r) F) (y : GS r F ⧸ H) :
    A • AddAction.stabilizer (PP r F) y = AddAction.stabilizer (PP r F) (lG A • y) := by
  ext X
  rw [mem_wAct, AddAction.mem_stabilizer_iff, AddAction.mem_stabilizer_iff, vadd_def, vadd_def,
    ← smul_left_cancel_iff (lG A), ← mul_smul, ← mul_smul, uG_mul_lG, mul_smul]

theorem exists_psi (w : Fin r → F) (hr : 2 ≤ r) : ∃ ψ : Fin r → F, ψ ≠ 0 ∧ ψ ⬝ᵥ w = 0 := by
  by_cases hw : w = 0
  · refine ⟨Pi.single ⟨0, by omega⟩ 1, ?_, by simp [hw]⟩
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp at this
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    obtain ⟨j, hj⟩ : ∃ j : Fin r, j ≠ i := by
      by_contra hcon
      push Not at hcon
      have h0 := hcon ⟨0, by omega⟩
      have h1 := hcon ⟨1, by omega⟩
      have := h0.trans h1.symm
      simp [Fin.ext_iff] at this
    refine ⟨w i • Pi.single j 1 - w j • Pi.single i 1, ?_, ?_⟩
    · intro h
      have := congrFun h j
      simp [Pi.single_apply, hj] at this
      exact hi this
    · simp [sub_dotProduct, smul_dotProduct, mul_comm]

/-- The transvection `1 + w ψᵀ` of `SL(r)`. -/
def tvSL (w ψ : Fin r → F) (h : ψ ⬝ᵥ w = 0) : Matrix.SpecialLinearGroup (Fin r) F :=
  ⟨1 + vecMulVec w ψ, by
    rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, h, add_zero]⟩

theorem eq_zero_of_inv (hr : 2 ≤ r) (hnt : NoRankOne H) (y : GS r F ⧸ H)
    (hinv : ∀ A : Matrix.SpecialLinearGroup (Fin r) F,
      A • AddAction.stabilizer (PP r F) y = AddAction.stabilizer (PP r F) y)
    (X : PP r F) (hX : X ∈ AddAction.stabilizer (PP r F) y) : X = 0 := by
  have key : ∀ w : Fin r → F, X *ᵥ w = 0 := by
    intro w
    obtain ⟨ψ, hψ, hψw⟩ := exists_psi w hr
    by_contra hXw
    have h1 : X * ((tvSL w ψ hψw : Matrix.SpecialLinearGroup (Fin r) F) : Matrix (Fin r) (Fin r) F)
        ∈ AddAction.stabilizer (PP r F) y := by
      have := hinv (tvSL w ψ hψw)
      rw [← mem_wAct, this]
      exact hX
    have h2 := sub_mem h1 hX
    have h3 : X * ((tvSL w ψ hψw : Matrix.SpecialLinearGroup (Fin r) F) : Matrix (Fin r) (Fin r) F)
        - X = vecMulVec (X *ᵥ w) ψ := by
      simp [tvSL, Matrix.mul_add, Matrix.mul_vecMulVec]
    rw [h3] at h2
    exact not_rank_one H hnt y _ ψ hXw hψ h2
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  simpa using this

theorem core (hr : 3 ≤ r) (hnt : NoRankOne H)
    (hidx : ∀ K : Subgroup (Matrix.SpecialLinearGroup (Fin r) F), K ≠ ⊤ → Fintype.card F + 1 < K.index)
    (hlt : H.index * (Fintype.card F - 1) < Fintype.card F ^ (r + 2) - Fintype.card F) : False := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, Fintype.card F = s + 2 := ⟨Fintype.card F - 2, by
    have := Fintype.one_lt_card (α := F); omega⟩
  set q := Fintype.card F with hq
  set t := q ^ r with ht
  have htpos : 0 < t := pow_pos (by omega) _
  have hqr : q ^ (r + 2) = t * q ^ 2 := by rw [pow_add]
  set m := H.index with hm
  have hmS : Nat.card (GS r F ⧸ H) = m := rfl
  have hlt' : m * (s + 1) + q < t * q ^ 2 := by
    rw [hqr] at hlt
    have : q - 1 = s + 1 := by omega
    rw [this] at hlt
    omega
  let y0 : GS r F ⧸ H := ((1 : GS r F) : GS r F ⧸ H)
  have htq : q ^ 2 ≤ t := pow_le_pow_right₀ (by omega) (by omega)
  -- the stabiliser is nonzero
  have hne : AddAction.stabilizer (PP r F) y0 ≠ ⊥ := by
    intro hbot
    have h1 := card_orbit_mul_stab H y0
    rw [hbot, AddSubgroup.card_bot, mul_one] at h1
    have h2 : Nat.card (AddAction.orbit (PP r F) y0) ≤ m :=
      Nat.card_le_card_of_injective (Subtype.val) Subtype.val_injective
    nlinarith
  have hcount := count_W H hnt
  have hW : (Set.range (fun y : GS r F ⧸ H => AddAction.stabilizer (PP r F) y)).ncard ≤ q + 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : (q + 2) * t ≤ m := le_trans (Nat.mul_le_mul_right t hcon) hcount
    have h2 := Nat.mul_le_mul_right (s + 1) h1
    nlinarith
  have hK : MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin r) F)
      (AddAction.stabilizer (PP r F) y0) = ⊤ := by
    by_contra hKt
    have h1 := hidx _ hKt
    rw [MulAction.index_stabilizer] at h1
    have h2 : (MulAction.orbit (Matrix.SpecialLinearGroup (Fin r) F)
        (AddAction.stabilizer (PP r F) y0)) ⊆
        Set.range (fun y : GS r F ⧸ H => AddAction.stabilizer (PP r F) y) := by
      rintro _ ⟨A, rfl⟩
      exact ⟨lG A • y0, (wAct_stab H A y0).symm⟩
    have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
    omega
  have hinv : ∀ A : Matrix.SpecialLinearGroup (Fin r) F,
      A • AddAction.stabilizer (PP r F) y0 = AddAction.stabilizer (PP r F) y0 := by
    intro A
    have : A ∈ MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin r) F)
        (AddAction.stabilizer (PP r F) y0) := by rw [hK]; trivial
    exact this
  apply hne
  rw [eq_bot_iff]
  intro X hX
  rw [AddSubgroup.mem_bot]
  exact eq_zero_of_inv H (by omega) hnt y0 hinv X hX

end CFSG.Applications.LeanEval.FiveTransitive.Patton.SR
